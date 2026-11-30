-- Prove2me | Definitions.hex_bf.hex_65.Def_HCLS_C6
-- name    : HCLS_C6
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:04:57.829325+00:00
-- url     : https://prove2.me/theorems/bf655590-caae-4351-a3e7-1cbb1ad10ffa
-- title:
--   HCLS library C6: root sampler
-- statement:
--   Library unit for the hard-core local sampler (simplified rational factory): verified machine code for the root sampler of a free vertex — a two-coin loop using, for every child, a coin of mean 1/(1+R_i) built from Bernoulli samplers and the signed factory — with exact unoccupied law 1/(1+R) and bounded expected cost.
-- source:
--   Library for: Thomas Chen, Perfect Local Sampling and Subquadratic Counting below the Hard-Core Uniqueness Threshold, STOC 2027 submission #462, Theorem 1 (simplified rational-coefficient factory).

import Definitions.hex_91.hex_4e.Def_HCLS_B2
import Definitions.hex_74.hex_9c.Def_HCLS_B3
import Theorems.hex_34.hex_0c.Thm_HardCoreLocalSampling_Local_exact_recursion

section
namespace HCLS
open HardCoreLocalSampling.Local

def insSeq : List Instr → Stmt
  | [] => .skip
  | i :: l => .seq (.ins i) (insSeq l)

section Generic
variable {O : Oracle} {ξ : ℕ → ℕ → Bool}

theorem rt_dexec_insSeq (l : List Instr) (hl : ∀ i ∈ l, ∀ d, i ≠ .flip d) (c : Config) :
    DExec O ξ (insSeq l) c (l.foldl (exec O (fun _ => false) ξ) c) := by
  induction l generalizing c with
  | nil => exact DExec.skip c
  | cons i l ih =>
    exact DExec.seq _ _ _ _ _ (DExec.ins i c (hl i (by simp)))
      (ih (fun j hj => hl j (by simp [hj])) _)

theorem rt_wf_insSeq (l : List Instr) (hl : ∀ i ∈ l, instrPlain i = true) :
    (insSeq l).WF = true := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [insSeq, Stmt.WF, Bool.and_eq_true]
    exact ⟨hl i (by simp), ih (fun j hj => hl j (by simp [hj]))⟩

theorem rt_call_le {s t : Stmt} {c : Config} {P : Config → Prop} {bs outs : List ℕ} {lo out : ℕ}
    (hout : out ∈ outs) {p1 p0 : ENNReal}
    (hall : ∀ n, AllDone P (sem O ξ s n c))
    (hlaw : ∀ F, Insens bs outs lo F → Ep O ξ s F c ≤ p1 * F (setN c out 1) + p0 * F (setN c out 0))
    {f : Config → ENNReal} {A1 A0 : ENNReal}
    (hleaf : ∀ c', P c' → Ep O ξ t f c' ≤ if c'.N out = 1 then A1 else A0) :
    Ep O ξ (.seq s t) f c ≤ p1 * A1 + p0 * A0 := by
  rw [Ep_seq]
  calc Ep O ξ s (fun c' => Ep O ξ t f c') c
      ≤ Ep O ξ s (fun c' => if c'.N out = 1 then A1 else A0) c := Ep_mono_all s c hall hleaf
    _ ≤ p1 * (if (setN c out 1).N out = 1 then A1 else A0) +
          p0 * (if (setN c out 0).N out = 1 then A1 else A0) := by
        apply hlaw
        intro c₁ c₂ h
        simp only [h.1 out (Or.inr hout)]
    _ = p1 * A1 + p0 * A0 := by simp [setN]

theorem rt_Ep_const_le (S : Stmt) (M : ENNReal) (c : Config) : Ep O ξ S (fun _ => M) c ≤ M := by
  unfold Ep
  refine iSup_le fun n => ?_
  calc E O ξ S n (fun _ => M) 0 c ≤ E O ξ S n (fun _ => M) (fun _ => M) c :=
        E_mono _ _ (fun _ => le_rfl) (fun _ => zero_le) c
    _ = M := E_const _ _ _ _

theorem rt_E_split (S : Stmt) (n : ℕ) (c : Config) (acc : Config → ℕ) (B : ENNReal)
    (H : Config → ENNReal) :
    E O ξ S n (fun y => (acc y : ENNReal) + (B + H y)) (fun y => (acc y : ENNReal)) c ≤
      E O ξ S n (fun y => (acc y : ENNReal)) (fun y => (acc y : ENNReal)) c + B + Ep O ξ S H c := by
  have h1 := E_add (O := O) (ξ := ξ) S n (fun y => (acc y : ENNReal)) (fun y => B + H y)
    (fun y => (acc y : ENNReal)) (fun _ => 0) c
  simp only [add_zero] at h1
  rw [h1, add_assoc]
  gcongr
  have h2 := E_add (O := O) (ξ := ξ) S n (fun _ => B) H (fun _ => 0) (fun _ => 0) c
  simp only [add_zero] at h2
  rw [h2]
  gcongr
  · calc E O ξ S n (fun _ => B) (fun _ => 0) c ≤ E O ξ S n (fun _ => B) (fun _ => B) c :=
          E_mono _ _ (fun _ => le_rfl) (fun _ => zero_le) c
      _ = B := E_const _ _ _ _
  · exact le_iSup (fun m => E O ξ S m H 0 c) n

end Generic

theorem rt_lc_mul (a b d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (x y : ENNReal) :
    ENNReal.ofReal a * (ENNReal.ofReal b * x + ENNReal.ofReal d * y) =
      ENNReal.ofReal (a * b) * x + ENNReal.ofReal (a * d) * y := by
  rw [mul_add, ← mul_assoc, ← mul_assoc, ENNReal.ofReal_mul ha, ENNReal.ofReal_mul ha]

theorem rt_lc_add (a b d e : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e) (x y : ENNReal) :
    (ENNReal.ofReal a * x + ENNReal.ofReal b * y) + (ENNReal.ofReal d * x + ENNReal.ofReal e * y) =
      ENNReal.ofReal (a + d) * x + ENNReal.ofReal (b + e) * y := by
  rw [ENNReal.ofReal_add ha hd, ENNReal.ofReal_add hb he, add_mul, add_mul]
  ring

theorem rt_lc_le {a b a' b' : ℝ} (h1 : a ≤ a') (h2 : b ≤ b') (x y : ENNReal) :
    ENNReal.ofReal a * x + ENNReal.ofReal b * y ≤ ENNReal.ofReal a' * x + ENNReal.ofReal b' * y := by
  gcongr

theorem rt_div_ofReal (p q : ℕ) (hq : 0 < q) :
    (p : ENNReal) / (q : ENNReal) = ENNReal.ofReal ((p : ℝ) / q) := by
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hq)]
  simp

def qSetup : List Instr :=
  [.nconst 910 8, .add 911 910 900, .n2a 900 911, .nload 902 900, .add 912 rD rD,
   .add 913 912 911, .n2a 901 913, .nload 903 901, .add 914 rONE 900, .n2a 902 914,
   .lload 900 902, .mul 904 rED rK2, .mul 905 rED 902, .mul 906 rEN 903, .add 907 904 905,
   .add 907 907 906, .sub 908 905 906, .add 909 905 906, .nconst 915 0]

def qSet (v : ℕ) : List Instr := [.nconst 901 v, .nconst 915 1]

def qFacIn : List Instr := [.nconst 800 1, .lcopy 800 900, .ncopy 801 902, .ncopy 802 903]

def qQ3 (fac : Stmt) : Stmt :=
  .seq (insSeq qFacIn) (.seq fac (.ite (.njz 803) .skip (insSeq (qSet 0))))

def qQ2 (bern fac : Stmt) : Stmt :=
  .seq (insSeq [.ncopy 400 908, .ncopy 401 909])
    (.seq bern (.ite (.njz 402) (qQ3 fac) (insSeq (qSet 0))))

def qBody (bern fac : Stmt) : Stmt :=
  .seq (insSeq [.ncopy 400 904, .ncopy 401 907])
    (.seq bern (.ite (.njz 402) (qQ2 bern fac) (insSeq (qSet 1))))

def qcoinCode (bern fac : Stmt) : Stmt :=
  .seq (insSeq qSetup) (.loop (.njz 915) (qBody bern fac))

def rSetup : List Instr :=
  [.nconst 1008 4, .n2a 1000 1008, .nstore 1000 rZ, .nconst 1009 5, .n2a 1000 1009,
   .nstore 1000 rZ, .nconst 500 0]

def rAfterNode : List Instr := [.azero 1000, .nload 1004 1000, .nconst 1005 0]

def rCur : List Instr :=
  [.add 1007 1006 rONE, .nconst 1002 1, .n2a 1000 1002, .nstore 1000 1007, .ncopy 900 1006]

def rIBody (bern fac : Stmt) : Stmt :=
  .seq (insSeq rCur) (.seq (qcoinCode bern fac)
    (.ite (.njz 901) (insSeq [.add 1006 1004 rONE]) (insSeq [.add 1006 1006 rONE])))

def rInner (bern fac : Stmt) : Stmt := .loop (.njlt 1006 1004) (rIBody bern fac)

def rAfter : Stmt := .ite (.njlt 1004 1006) .skip (insSeq [.nconst 1001 0, .nconst 1005 1])

def rBody (bern fac : Stmt) : Stmt :=
  .seq (insSeq [.ncopy 400 rB, .add 401 rA rB])
    (.seq bern (.ite (.njz 402)
      (.seq (insSeq [.nconst 1006 0]) (.seq (rInner bern fac) rAfter))
      (insSeq [.nconst 1001 1, .nconst 1005 1])))

def rootCode (node bern fac : Stmt) : Stmt :=
  .seq (insSeq rSetup) (.seq node (.seq (insSeq rAfterNode) (.loop (.njz 1005) (rBody bern fac))))

theorem rootCode_WF (node bern fac : Stmt) (hn : node.WF = true) (hb : bern.WF = true)
    (hf : fac.WF = true) : (rootCode node bern fac).WF = true := by
  simp [rootCode, rBody, rInner, rIBody, rAfter, qcoinCode, qBody, qQ2, qQ3, Stmt.WF, hn, hb, hf,
    insSeq, rSetup, rAfterNode, rCur, qSetup, qSet, qFacIn, instrPlain]

section Children
variable (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (v0 : I.vertices)

noncomputable def rtOns : List I.vertices := orderedNeighbors I.graph (ctxD I []) v0

noncomputable def rtD (i : ℕ) : Finset I.vertices :=
  if h : i < (rtOns I v0).length then childDeleted I.graph (ctxD I []) v0 ⟨i, h⟩ else ∅

noncomputable def rtU (i : ℕ) : I.vertices :=
  if h : i < (rtOns I v0).length then (rtOns I v0)[i] else v0

noncomputable def rtR (i : ℕ) : ℝ := deletionOdds I.graph (lam : ℝ) (rtD I v0 i) (rtU I v0 i)

noncomputable def rtr (i : ℕ) : ℕ :=
  unfoldR I.graph lam (kP Δ lam) (hP Δ lam) (rtD I v0 i) (rtU I v0 i)

noncomputable def RF (x : Config) : Prop :=
  x.Lm 0 = v0.val ∧ x.Nm 0 = (rtOns I v0).length ∧
  ∀ i < (rtOns I v0).length, x.Lm (1 + i) = (rtU I v0 i).val ∧ x.Nm (8 + i) = rtr Δ lam I v0 i ∧
    x.Nm (8 + 2 * Δ + i) = scaleS (kP Δ lam) (rtr Δ lam I v0 i)

theorem rt_child (hs : Standing Δ lam) (hI : ValidInput I Δ) (hv0 : v0 ∉ ctxD I []) (i : ℕ)
    (hi : i < (rtOns I v0).length) :
    rtU I v0 i ∉ rtD I v0 i ∧ residualDegree I.graph (rtD I v0 i) (rtU I v0 i) ≤ Δ - 1 ∧
    ctxD I (v0.val :: (List.range i).map (fun j => (rtU I v0 j).val)) = rtD I v0 i ∧
    ((RloQ Δ lam / 2 : ℚ) ≤ (rtr Δ lam I v0 i : ℚ) / 2 ^ kP Δ lam ∧
      (rtr Δ lam I v0 i : ℚ) / 2 ^ kP Δ lam ≤ lam) ∧
    |rtR lam I v0 i - (rtr Δ lam I v0 i : ℝ) / 2 ^ kP Δ lam| ≤ deltaQ Δ lam ∧
    (RloQ Δ lam : ℝ) ≤ rtR lam I v0 i ∧ rtR lam I v0 i ≤ lam := by
  have h1 : rtU I v0 i ∉ rtD I v0 i := by
    simp only [rtU, rtD, dif_pos hi]
    exact child_not_mem I.graph (ctxD I []) v0 hv0 ⟨i, hi⟩
  have h2 : residualDegree I.graph (rtD I v0 i) (rtU I v0 i) ≤ Δ - 1 := by
    simp only [rtU, rtD, dif_pos hi]
    exact (exact_recursion I.graph lam hs.1 hs.2.1 hs.2.2 hI.1 (ctxD I []) v0 hv0).2 ⟨i, hi⟩
  have hcf := center_facts Δ lam hs I.graph hI.1 (rtD I v0 i) (rtU I v0 i) h1 h2
  refine ⟨h1, h2, ?_, hcf.1, ?_, ?_⟩
  · have hc := ctxD_child I Δ hI.1 [] v0 i hi
    have hr := residO_eq I Δ hI.1 [] v0
    simp only [List.nil_append] at hc
    rw [hr] at hc
    have hl : (List.map Subtype.val (orderedNeighbors I.graph (ctxD I []) v0)).take i =
        (List.range i).map (fun j => (rtU I v0 j).val) := by
      apply List.ext_getElem
      · have hi' : i < (orderedNeighbors I.graph (ctxD I []) v0).length := hi
        simp; omega
      · intro n h1 h2
        simp only [List.getElem_take, List.getElem_map, List.getElem_range, rtU]
        have : n < (rtOns I v0).length := by simp at h2; omega
        rw [dif_pos this]; rfl
    rw [hl] at hc
    rw [hc]; simp only [rtD, dif_pos hi]
  · exact hcf.2.2.2
  · exact odds_bounds Δ lam hs I.graph hI.1 (rtD I v0 i) (rtU I v0 i) h1

theorem rt_rec (hs : Standing Δ lam) (hI : ValidInput I Δ) (hv0 : v0 ∉ ctxD I []) :
    deletionOdds I.graph (lam : ℝ) (ctxD I []) v0 =
      lam * ∏ i ∈ Finset.range (rtOns I v0).length, (1 + rtR lam I v0 i)⁻¹ := by
  rw [(exact_recursion I.graph lam hs.1 hs.2.1 hs.2.2 hI.1 (ctxD I []) v0 hv0).1]
  congr 1
  rw [← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h' : (i : ℕ) < (rtOns I v0).length := i.isLt
  simp only [rtR, rtD, rtU, dif_pos h']
  rfl

theorem rt_map_range {α : Type*} {n : ℕ} {g : ℕ → α} {l : List α} (h : (List.range n).map g = l) :
    n = l.length ∧ ∀ i (hi : i < l.length), g i = l[i] := by
  subst h; simp

theorem rt_us (hI : ValidInput I Δ) :
    residO I.oracle Δ [] v0.val = (rtOns I v0).map Subtype.val := residO_eq I Δ hI.1 [] v0

theorem rt_take (hI : ValidInput I Δ) (i : ℕ) (hi : i < (rtOns I v0).length) :
    (residO I.oracle Δ [] v0.val).take i = (List.range i).map (fun j => (rtU I v0 j).val) := by
  rw [rt_us Δ I v0 hI]
  apply List.ext_getElem
  · simp; omega
  · intro n h1 h2
    simp only [List.getElem_take, List.getElem_map, List.getElem_range, rtU]
    have : n < (rtOns I v0).length := by simp at h2; omega
    rw [dif_pos this]

theorem rt_RF_of_node (hs : Standing Δ lam) (hI : ValidInput I Δ) (hv0 : v0 ∉ ctxD I [])
    (x : Config) (hV : frV Δ x 0 = v0.val)
    (hU : frUs Δ x 0 = residO I.oracle Δ [] v0.val)
    (hR : frRs Δ x 0 = (childrenO I.oracle Δ [] v0.val).map
      fun cu => unfoldO I.oracle Δ lam (kP Δ lam) (hP Δ lam) cu.1 cu.2)
    (hS : frSs Δ x 0 = ((childrenO I.oracle Δ [] v0.val).map
      fun cu => unfoldO I.oracle Δ lam (kP Δ lam) (hP Δ lam) cu.1 cu.2).map (scaleS (kP Δ lam))) :
    RF Δ lam I v0 x := by
  have hfb : fb Δ 0 = 0 := by simp [fb]
  simp only [frV, frUs, frRs, frSs, frD, hfb, zero_add] at hV hU hR hS
  rw [rt_us Δ I v0 hI] at hU
  obtain ⟨hlen, hU'⟩ := rt_map_range hU
  obtain ⟨-, hR'⟩ := rt_map_range hR
  obtain ⟨-, hS'⟩ := rt_map_range hS
  simp only [List.length_map] at hlen
  refine ⟨hV, hlen, fun i hi => ⟨?_, ?_, ?_⟩⟩
  · rw [hU' i (by simp [hi])]
    simp [rtU, hi]
  · have hc := rt_child Δ lam I v0 hs hI hv0 i hi
    have hi2 : i < ((childrenO I.oracle Δ [] v0.val).map
        fun cu => unfoldO I.oracle Δ lam (kP Δ lam) (hP Δ lam) cu.1 cu.2).length := by
      simp [childrenO, rt_us Δ I v0 hI, hi]
    have hh := hR' i hi2
    rw [show oR i = 8 + i from rfl] at hh
    rw [hh]
    simp only [childrenO, List.getElem_map, List.getElem_range, List.nil_append]
    rw [rt_take Δ I v0 hI i hi]
    have hg : (residO I.oracle Δ [] v0.val).getD i 0 = (rtU I v0 i).val := by
      rw [rt_us Δ I v0 hI]; simp [rtU, hi]
    rw [hg, unfoldO_eq I Δ hI.1, hc.2.2.1]
    rfl
  · have hc := rt_child Δ lam I v0 hs hI hv0 i hi
    have hi2 : i < (((childrenO I.oracle Δ [] v0.val).map
        fun cu => unfoldO I.oracle Δ lam (kP Δ lam) (hP Δ lam) cu.1 cu.2).map
          (scaleS (kP Δ lam))).length := by
      simp [childrenO, rt_us Δ I v0 hI, hi]
    have hh := hS' i hi2
    rw [show oS Δ i = 8 + 2 * Δ + i from rfl] at hh
    rw [hh]
    simp only [childrenO, List.getElem_map, List.getElem_range, List.nil_append]
    rw [rt_take Δ I v0 hI i hi]
    have hg : (residO I.oracle Δ [] v0.val).getD i 0 = (rtU I v0 i).val := by
      rw [rt_us Δ I v0 hI]; simp [rtU, hi]
    rw [hg, unfoldO_eq I Δ hI.1, hc.2.2.1]
    rfl

end Children

def gl : Instr → Bool
  | .nconst .. => true
  | .ncopy .. => true
  | .add .. => true
  | .sub .. => true
  | .mul .. => true
  | .nload .. => true
  | .nstore .. => true
  | .n2a .. => true
  | .lload .. => true
  | .lcopy .. => true
  | .azero .. => true
  | _ => false

def wN : Instr → List ℕ
  | .nconst d _ => [d]
  | .ncopy d _ => [d]
  | .add d _ _ => [d]
  | .sub d _ _ => [d]
  | .mul d _ _ => [d]
  | .nload d _ => [d]
  | _ => []

def wL : Instr → List ℕ
  | .lload d _ => [d]
  | .lcopy d _ => [d]
  | _ => []

def wA : Instr → List ℕ
  | .n2a d _ => [d]
  | .azero d => [d]
  | _ => []

def wM : Instr → Bool
  | .nstore .. => true
  | _ => false

section GlueLemmas
variable {O : Oracle} {ω : ℕ → Bool} {ξ : ℕ → ℕ → Bool}

theorem rt_exec_frame (i : Instr) (hg : gl i = true) (c : Config) :
    (∀ r, r ∉ wN i → (exec O ω ξ c i).N r = c.N r) ∧
    (∀ r, r ∉ wL i → (exec O ω ξ c i).L r = c.L r) ∧
    (∀ r, r ∉ wA i → (exec O ω ξ c i).A r = c.A r) ∧
    (exec O ω ξ c i).result = c.result ∧
    (exec O ω ξ c i).Lm = c.Lm ∧ (exec O ω ξ c i).Am = c.Am ∧
    (wM i = false → (exec O ω ξ c i).Nm = c.Nm) := by
  cases i <;> simp_all [gl, wN, wL, wA, wM, exec, Config.next, Config.charge, Function.update_apply]

theorem rt_fold_frame (l : List Instr) (hg : ∀ i ∈ l, gl i = true) (c : Config) :
    (∀ r, (∀ i ∈ l, r ∉ wN i) → (l.foldl (exec O ω ξ) c).N r = c.N r) ∧
    (∀ r, (∀ i ∈ l, r ∉ wL i) → (l.foldl (exec O ω ξ) c).L r = c.L r) ∧
    (∀ r, (∀ i ∈ l, r ∉ wA i) → (l.foldl (exec O ω ξ) c).A r = c.A r) ∧
    (l.foldl (exec O ω ξ) c).result = c.result ∧
    (l.foldl (exec O ω ξ) c).Lm = c.Lm ∧ (l.foldl (exec O ω ξ) c).Am = c.Am ∧
    ((∀ i ∈ l, wM i = false) → (l.foldl (exec O ω ξ) c).Nm = c.Nm) := by
  induction l generalizing c with
  | nil => simp
  | cons i l ih =>
    have h1 := rt_exec_frame (O := O) (ω := ω) (ξ := ξ) i (hg i (by simp)) c
    have h2 := ih (fun j hj => hg j (by simp [hj])) (exec O ω ξ c i)
    simp only [List.foldl_cons]
    refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, ?_, ?_, ?_, fun hm => ?_⟩
    · rw [h2.1 r (fun j hj => hr j (by simp [hj])), h1.1 r (hr i (by simp))]
    · rw [h2.2.1 r (fun j hj => hr j (by simp [hj])), h1.2.1 r (hr i (by simp))]
    · rw [h2.2.2.1 r (fun j hj => hr j (by simp [hj])), h1.2.2.1 r (hr i (by simp))]
    · rw [h2.2.2.2.1, h1.2.2.2.1]
    · rw [h2.2.2.2.2.1, h1.2.2.2.2.1]
    · rw [h2.2.2.2.2.2.1, h1.2.2.2.2.2.1]
    · rw [h2.2.2.2.2.2.2 (fun j hj => hm j (by simp [hj])), h1.2.2.2.2.2.2 (hm i (by simp))]

def OpsLe (V lb : ℕ) (c : Config) : Instr → Prop
  | .nconst _ v => v ≤ V
  | .ncopy _ s => c.N s ≤ V
  | .add _ x y => c.N x + c.N y ≤ V
  | .sub _ x y => c.N x ≤ V ∧ c.N y ≤ V
  | .mul _ x y => c.N x ≤ V ∧ c.N y ≤ V
  | .nload _ a => c.A a ≤ V ∧ c.Nm (c.A a) ≤ V
  | .nstore a s => c.A a ≤ V ∧ c.N s ≤ V
  | .n2a _ s => c.N s ≤ V
  | .lload _ a => c.A a ≤ V ∧ Nat.size (c.Lm (c.A a)) ≤ lb
  | .lcopy _ s => Nat.size (c.L s) ≤ lb
  | .azero _ => True
  | _ => False

def Ch (V : ℕ) : ℕ := 1 + 3 * (Nat.size V + 1) ^ 2

theorem rt_sz_le {x V : ℕ} (h : x ≤ V) : Nat.size x ≤ Nat.size V := Nat.size_le_size h

theorem rt_exec_cost (V lb : ℕ) (c : Config) (i : Instr) (h : OpsLe V lb c i) :
    (exec O ω ξ c i).word ≤ c.word + Ch V ∧ (exec O ω ξ c i).bit ≤ c.bit + (Ch V + lb) := by
  have hB : ∀ x, x ≤ V → Nat.size x ≤ Nat.size V := fun x hx => rt_sz_le hx
  have hsq : Nat.size V + 1 ≤ (Nat.size V + 1) ^ 2 := by nlinarith
  match i, h with
  | .lload d a, ⟨h1, h2⟩ =>
    have := hB _ h1
    simp only [exec, Config.next, Config.charge, Ch, sz]; constructor <;> omega
  | .lcopy d s', h =>
    have h' : Nat.size (c.L s') ≤ lb := h
    simp only [exec, Config.next, Config.charge, Ch, sz]; constructor <;> omega
  | .azero d, _ =>
    simp only [exec, Config.next, Config.charge, Ch, sz]; constructor <;> omega
  | .n2a d s', h =>
    have := hB _ h
    simp only [exec, Config.next, Config.charge, Ch, sz]; constructor <;> omega
  | .nconst d v, h =>
    have := hB _ h
    simp only [exec, Config.next, Config.charge, Ch, sz]; constructor <;> omega
  | .ncopy d s', h =>
    have := hB _ h
    simp only [exec, Config.next, Config.charge, Ch, sz]; constructor <;> omega
  | .nload d a, ⟨h1, h2⟩ =>
    have := hB _ h1; have := hB _ h2
    simp only [exec, Config.next, Config.charge, Ch, sz]; constructor <;> omega
  | .nstore a s', ⟨h1, h2⟩ =>
    have := hB _ h1; have := hB _ h2
    simp only [exec, Config.next, Config.charge, Ch, sz]; constructor <;> omega
  | .add d x y, h =>
    have := hB _ h; have := hB _ (le_trans (Nat.le_add_right _ _) h)
    have := hB _ (le_trans (Nat.le_add_left _ _) h)
    simp only [exec, Config.next, Config.charge, Ch, sz]; constructor <;> omega
  | .sub d x y, ⟨h1, h2⟩ =>
    have := hB _ h1; have := hB _ h2; have := hB _ (le_trans (Nat.sub_le (c.N x) (c.N y)) h1)
    simp only [exec, Config.next, Config.charge, Ch, sz]; constructor <;> omega
  | .mul d x y, ⟨h1, h2⟩ =>
    have := hB _ h1; have := hB _ h2
    have hm : (Nat.size (c.N x) + 1) * (Nat.size (c.N y) + 1) ≤ (Nat.size V + 1) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    simp only [exec, Config.next, Config.charge, Ch, sz]; constructor <;> omega

theorem rt_fold_cost (V lb : ℕ) (l : List Instr) (c : Config)
    (h : ∀ k (hk : k < l.length), OpsLe V lb ((l.take k).foldl (exec O ω ξ) c) l[k]) :
    (l.foldl (exec O ω ξ) c).word ≤ c.word + l.length * Ch V ∧
      (l.foldl (exec O ω ξ) c).bit ≤ c.bit + l.length * (Ch V + lb) := by
  induction l generalizing c with
  | nil => simp
  | cons i l ih =>
    have h0 := rt_exec_cost (O := O) (ω := ω) (ξ := ξ) V lb c i (h 0 (by simp))
    have h1 := ih (exec O ω ξ c i) (fun k hk => h (k + 1) (by simp; omega))
    simp only [List.foldl_cons, List.length_cons]
    constructor
    · calc _ ≤ (exec O ω ξ c i).word + l.length * Ch V := h1.1
        _ ≤ c.word + Ch V + l.length * Ch V := by omega
        _ = c.word + (l.length + 1) * Ch V := by ring
    · calc _ ≤ (exec O ω ξ c i).bit + l.length * (Ch V + lb) := h1.2
        _ ≤ c.bit + (Ch V + lb) + l.length * (Ch V + lb) := by omega
        _ = c.bit + (l.length + 1) * (Ch V + lb) := by ring

end GlueLemmas

def OpsAll (V lb : ℕ) (O : Oracle) : List Instr → Config → Prop
  | [], _ => True
  | i :: l, c => OpsLe V lb c i ∧ OpsAll V lb O l (exec O (fun _ => false) noExt c i)

theorem rt_fold_cost' (V lb : ℕ) (O : Oracle) (l : List Instr) (c : Config)
    (h : OpsAll V lb O l c) :
    (l.foldl (exec O (fun _ => false) noExt) c).word ≤ c.word + l.length * Ch V ∧
      (l.foldl (exec O (fun _ => false) noExt) c).bit ≤ c.bit + l.length * (Ch V + lb) := by
  induction l generalizing c with
  | nil => simp
  | cons i l ih =>
    have h0 := rt_exec_cost (O := O) (ω := fun _ => false) (ξ := noExt) V lb c i h.1
    have h1 := ih _ h.2
    simp only [List.foldl_cons, List.length_cons]
    constructor
    · calc _ ≤ (exec O (fun _ => false) noExt c i).word + l.length * Ch V := h1.1
        _ ≤ c.word + Ch V + l.length * Ch V := by omega
        _ = c.word + (l.length + 1) * Ch V := by ring
    · calc _ ≤ (exec O (fun _ => false) noExt c i).bit + l.length * (Ch V + lb) := h1.2
        _ ≤ c.bit + (Ch V + lb) + l.length * (Ch V + lb) := by omega
        _ = c.bit + (l.length + 1) * (Ch V + lb) := by ring

section QSetup
variable (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (v0 : I.vertices) (lb : ℕ)

def EDv : ℕ := etaD Δ lam.num.toNat lam.den
def ENv : ℕ := etaN Δ lam.num.toNat lam.den
def Wq : ℕ := EDv Δ lam + ENv Δ lam + 2 ^ kP Δ lam + 3 * maxR Δ lam + 3 * Δ + 10
def Vq : ℕ := 3 * (Wq Δ lam * Wq Δ lam)

theorem rt_d_le (hI : ValidInput I Δ) : (rtOns I v0).length ≤ Δ := by
  have h := hI.1 v0
  simp only [residualDegree, Finset.sdiff_empty] at h
  simp only [rtOns, orderedNeighbors, Finset.length_sort]
  exact le_trans (Finset.card_le_card Finset.sdiff_subset) h

theorem rt_r_le (hs : Standing Δ lam) (hI : ValidInput I Δ) (hv0 : v0 ∉ ctxD I []) (i : ℕ)
    (hi : i < (rtOns I v0).length) : rtr Δ lam I v0 i ≤ maxR Δ lam := by
  have hc := (rt_child Δ lam I v0 hs hI hv0 i hi).2.2.1
  have := unfoldO_le I.oracle Δ lam (kP Δ lam) (hP Δ lam)
    (v0.val :: (List.range i).map (fun j => (rtU I v0 j).val)) (rtU I v0 i).val
  rw [unfoldO_eq I Δ hI.1, hc] at this
  exact this

theorem q_setup (hs : Standing Δ lam) (hI : ValidInput I Δ) (hv0 : v0 ∉ ctxD I []) (x : Config)
    (i : ℕ) (hP : ParamsOK Δ lam x) (hL : LabOK lb x) (hRF : RF Δ lam I v0 x) (hx : x.N 900 = i)
    (hi : i < (rtOns I v0).length) :
    let c1 := qSetup.foldl (exec I.oracle (fun _ => false) noExt) x
    let r := rtr Δ lam I v0 i
    let S := scaleS (kP Δ lam) r
    let ED := EDv Δ lam
    let EN := ENv Δ lam
    let K := 2 ^ kP Δ lam
    c1.N 902 = r ∧ c1.N 903 = S ∧ c1.L 900 = (rtU I v0 i).val ∧ c1.N 904 = ED * K ∧
      c1.N 905 = ED * r ∧ c1.N 906 = EN * S ∧ c1.N 907 = ED * K + ED * r + EN * S ∧
      c1.N 908 = ED * r - EN * S ∧ c1.N 909 = ED * r + EN * S ∧ c1.N 915 = 0 ∧
      (∀ j, j / 100 ≠ 9 → c1.N j = x.N j ∧ c1.L j = x.L j ∧ c1.A j = x.A j) ∧
      c1.result = x.result ∧ MemEq x c1 ∧
      DCost x c1 (19 * Ch (Vq Δ lam)) (19 * (Ch (Vq Δ lam) + lb)) := by
  intro c1 r S ED EN K
  obtain ⟨hZ, hONE, hD, hA, hB, hK, hK2, hH, hHm1, hEN, hED, hFS⟩ := hP
  obtain ⟨hV0, hd0, hRF'⟩ := hRF
  obtain ⟨hu, hr, hS⟩ := hRF' i hi
  have hS' : x.Nm (Δ + Δ + (8 + i)) = S := by
    rw [show Δ + Δ + (8 + i) = 8 + 2 * Δ + i by ring]; exact hS
  have hfr := rt_fold_frame (O := I.oracle) (ω := fun _ => false) (ξ := noExt) qSetup
    (by decide) x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hfr.2.2.2.1, ?_, ?_⟩
  all_goals try (simp [c1, qSetup, exec, Config.next, Config.charge, Function.update_apply, hx, hr,
    hS', hu, hED, hK2, hEN, hONE, hD, ED, EN, EDv, ENv, K, r, S]; done)
  · intro j hj
    refine ⟨hfr.1 j ?_, hfr.2.1 j ?_, hfr.2.2.1 j ?_⟩ <;> simp [qSetup, wN, wL, wA] <;> omega
  · exact ⟨hfr.2.2.2.2.1, hfr.2.2.2.2.2.2 (by decide), hfr.2.2.2.2.2.1⟩
  · have hlen := rt_d_le Δ I v0 hI
    have hrM := rt_r_le Δ lam I v0 hs hI hv0 i hi
    have hSs := (mc_scale_facts (kP Δ lam) (rtr Δ lam I v0 i)).2.1
    have hWd : Wq Δ lam = etaD Δ lam.num.toNat lam.den + etaN Δ lam.num.toNat lam.den +
        2 ^ kP Δ lam + 3 * maxR Δ lam + 3 * Δ + 10 := rfl
    have hVd : Vq Δ lam = 3 * (Wq Δ lam * Wq Δ lam) := rfl
    have hWW : Wq Δ lam ≤ Wq Δ lam * Wq Δ lam := Nat.le_mul_self _
    have p1 : etaD Δ lam.num.toNat lam.den * 2 ^ kP Δ lam ≤ Wq Δ lam * Wq Δ lam :=
      Nat.mul_le_mul (by omega) (by omega)
    have p2 : etaD Δ lam.num.toNat lam.den * rtr Δ lam I v0 i ≤ Wq Δ lam * Wq Δ lam :=
      Nat.mul_le_mul (by omega) (by omega)
    have p3 : etaN Δ lam.num.toNat lam.den * scaleS (kP Δ lam) (rtr Δ lam I v0 i) ≤
        Wq Δ lam * Wq Δ lam := Nat.mul_le_mul (by omega) (by omega)
    have hlab1 := hL.2 (1 + i)
    have hlab2 := hL.2 (i + 1)
    have hS2 : x.Nm (Δ + Δ + (8 + i)) = scaleS (kP Δ lam) (rtr Δ lam I v0 i) := hS'
    refine rt_fold_cost' (Vq Δ lam) lb I.oracle qSetup x ?_
    simp [OpsAll, qSetup, OpsLe, exec, Config.next, Config.charge, Function.update_apply, hx, hr,
      hS2, hED, hK2, hEN, hONE, hD, hZ]
    omega

end QSetup

def BernOK (bern : Stmt) (C : ℕ → ℕ) : Prop := ∀ (O : Oracle) (c : Config),
    c.N (blk bBern 0) ≤ c.N (blk bBern 1) → 0 < c.N (blk bBern 1) →
    (∀ n, AllDone (fun c' => RegFrame [bBern] [] c c' ∧ MemEq c c' ∧ c'.N (blk bBern 2) ≤ 1)
      (sem O noExt bern n c)) ∧
    (∀ (lo : ℕ) (f : Config → ENNReal), Insens [bBern] [blk bBern 2] lo f →
      Ep O noExt bern f c ≤
        (c.N (blk bBern 0) : ENNReal) / (c.N (blk bBern 1) : ENNReal) *
            f (setN c (blk bBern 2) 1) +
          ((c.N (blk bBern 1) - c.N (blk bBern 0) : ℕ) : ENNReal) / (c.N (blk bBern 1) : ENNReal) *
            f (setN c (blk bBern 2) 0)) ∧
    CostBound O bern c (C (c.N (blk bBern 1))) (C (c.N (blk bBern 1)))

noncomputable def FacOK (Δ : ℕ) (lam : ℚ) (S : Stmt) (K : ℕ) : Prop :=
    ∀ (I : LocalInstance) (lb : ℕ) (c : Config) (hu : c.L (blk bFac 0) ∈ I.vertices),
      ValidInput I Δ → OracleOK I.oracle Δ lb → LabOK lb c → ParamsOK Δ lam c →
      let j := c.N (blk bFac 0)
      let r := c.N (blk bFac 1)
      let D := ctxD I (ctxOf Δ c j)
      let u : I.vertices := ⟨c.L (blk bFac 0), hu⟩
      let z := zOf (etaQ Δ lam) (kP Δ lam) r (deletionOdds I.graph (lam : ℝ) D u)
      (∀ j' < j, frCur Δ c j' ≤ Δ + 1) →
      u ∉ D → residualDegree I.graph D u ≤ Δ - 1 →
      r = unfoldR I.graph lam (kP Δ lam) (hP Δ lam) D u →
      c.N (blk bFac 2) = scaleS (kP Δ lam) r →
      (∀ n, AllDone (fun c' => RegFrame bsFac [] c c' ∧ MemBelow (fb Δ j) c c' ∧
        c'.N (blk bFac 3) ≤ 1) (sem I.oracle noExt S n c)) ∧
      (∀ f : Config → ENNReal, Insens bsFac [blk bFac 3] (fb Δ j) f →
        Ep I.oracle noExt S f c ≤
          ENNReal.ofReal ((1 + z) / 2) * f (setN c (blk bFac 3) 1) +
            ENNReal.ofReal ((1 - z) / 2) * f (setN c (blk bFac 3) 0)) ∧
      CostBound I.oracle S c (K * (j + 1) ^ 2) (K * (lb + 1) * (j + 1) ^ 2)

def bsQ : List ℕ := [bQ, bFac, bNode, bBern, bUnf, bResid, bMemb, bSqrt]

def QI (Δ lb : ℕ) (c1 y : Config) : Prop :=
  (∀ j, j / 100 ∉ bsFac → j ≠ 901 → j ≠ 915 → y.N j = c1.N j) ∧
  (∀ j, j / 100 ∉ bsFac → y.L j = c1.L j ∧ y.A j = c1.A j) ∧
  MemBelow (fb Δ 1) c1 y ∧ y.result = c1.result ∧ LabOK lb y ∧ (y.N 915 = 0 ∨ y.N 901 ≤ 1) ∧
    y.N 915 ≤ 1

theorem rt_noflip (l : List Instr) (hg : ∀ i ∈ l, gl i = true) : ∀ i ∈ l, ∀ d, i ≠ .flip d := by
  intro i hi d h
  subst h
  simpa [gl] using hg _ hi

theorem rt_Ep_skip {O : Oracle} {ξ : ℕ → ℕ → Bool} (f : Config → ENNReal) (c : Config) :
    Ep O ξ .skip f c = f c := by
  unfold Ep; simp only [E_skip, iSup_const]

theorem rt_lab_fold {O : Oracle} {Δ lb : ℕ} (hO : OracleOK O Δ lb) (l : List Instr) (c : Config)
    (hc : LabOK lb c) : LabOK lb (l.foldl (exec O (fun _ => false) noExt) c) := by
  induction l generalizing c with
  | nil => exact hc
  | cons i l ih => exact ih _ (r2_lab_exec hO _ c i hc)

theorem rt_lab_alldone {O : Oracle} {Δ lb : ℕ} (hO : OracleOK O Δ lb) (S : Stmt) (n : ℕ)
    (c : Config) (hc : LabOK lb c) : AllDone (LabOK lb) (sem O noExt S n c) := by
  unfold AllDone
  exact rules_All_imp _ (LabOK_sem hO S n c hc) (fun r hr => by
    cases r with
    | done c' => exact hr
    | part c' => trivial)

theorem rt_QI_fold {O : Oracle} {Δ lb : ℕ} (hO : OracleOK O Δ lb) (l : List Instr)
    (hg : ∀ i ∈ l, gl i = true) (hN : ∀ i ∈ l, ∀ r ∈ wN i, r / 100 ∈ bsFac)
    (hL : ∀ i ∈ l, ∀ r ∈ wL i, r / 100 ∈ bsFac) (hA : ∀ i ∈ l, ∀ r ∈ wA i, r / 100 ∈ bsFac)
    (hM : ∀ i ∈ l, wM i = false) {c1 y : Config} (h : QI Δ lb c1 y) :
    QI Δ lb c1 (l.foldl (exec O (fun _ => false) noExt) y) := by
  have hfr := rt_fold_frame (O := O) (ω := fun _ => false) (ξ := noExt) l hg y
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have nN : ∀ r, r / 100 ∉ bsFac → ∀ i ∈ l, r ∉ wN i := fun r hr i hi hri => hr (hN i hi r hri)
  have nL : ∀ r, r / 100 ∉ bsFac → ∀ i ∈ l, r ∉ wL i := fun r hr i hi hri => hr (hL i hi r hri)
  have nA : ∀ r, r / 100 ∉ bsFac → ∀ i ∈ l, r ∉ wA i := fun r hr i hi hri => hr (hA i hi r hri)
  refine ⟨fun j hj h9 h15 => ?_, fun j hj => ?_, fun a ha => ?_, ?_, rt_lab_fold hO l y h5, ?_⟩
  · rw [hfr.1 j (nN j hj)]; exact h1 j hj h9 h15
  · rw [hfr.2.1 j (nL j hj), hfr.2.2.1 j (nA j hj)]; exact h2 j hj
  · rw [hfr.2.2.2.2.1, hfr.2.2.2.2.2.2 hM, hfr.2.2.2.2.2.1]; exact h3 a ha
  · rw [hfr.2.2.2.1]; exact h4
  · rw [hfr.1 901 (nN _ (by decide)), hfr.1 915 (nN _ (by decide))]; exact h6

theorem rt_QI_bern {Δ lb : ℕ} {c1 y y' : Config} (h : QI Δ lb c1 y)
    (hR : RegFrame [bBern] [] y y') (hM : MemEq y y') (hl : LabOK lb y') : QI Δ lb c1 y' := by
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := h
  have hsub : ∀ b ∈ [bBern], b ∈ bsFac := by decide
  have n4 : ∀ j, j / 100 ∉ bsFac → j / 100 ∉ [bBern] := fun j hj e => hj (hsub _ e)
  refine ⟨fun j hj a b => ?_, fun j hj => ?_, fun a ha => ?_, hR.2.2.trans h4, hl, ?_⟩
  · rw [hR.1 j (n4 j hj) (by simp)]; exact h1 j hj a b
  · rw [(hR.2.1 j (n4 j hj)).1, (hR.2.1 j (n4 j hj)).2]; exact h2 j hj
  · rw [hM.1, hM.2.1, hM.2.2]; exact h3 a ha
  · rw [hR.1 901 (by decide) (by simp), hR.1 915 (by decide) (by simp)]; exact h6

theorem rt_QI_fac {Δ lb : ℕ} {c1 y y' : Config} (h : QI Δ lb c1 y)
    (hR : RegFrame bsFac [] y y') (hM : MemBelow (fb Δ 1) y y') (hl : LabOK lb y') :
    QI Δ lb c1 y' := by
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := h
  refine ⟨fun j hj a b => ?_, fun j hj => ?_, fun a ha => ?_, hR.2.2.trans h4, hl, ?_⟩
  · rw [hR.1 j hj (by simp)]; exact h1 j hj a b
  · rw [(hR.2.1 j hj).1, (hR.2.1 j hj).2]; exact h2 j hj
  · obtain ⟨m1, m2, m3⟩ := hM a ha
    obtain ⟨k1, k2, k3⟩ := h3 a ha
    exact ⟨m1.trans k1, m2.trans k2, m3.trans k3⟩
  · rw [hR.1 901 (by decide) (by simp), hR.1 915 (by decide) (by simp)]; exact h6

theorem rt_QI_qset {O : Oracle} {Δ lb : ℕ} {c1 y : Config} (h : QI Δ lb c1 y) (v : ℕ)
    (hv : v ≤ 1) :
    QI Δ lb c1 ((qSet v).foldl (exec O (fun _ => false) noExt) y) ∧
      ((qSet v).foldl (exec O (fun _ => false) noExt) y).N 915 = 1 ∧
      ((qSet v).foldl (exec O (fun _ => false) noExt) y).N 901 = v := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [qSet, List.foldl_cons, List.foldl_nil, exec, Config.next, Config.charge]
  refine ⟨⟨fun j hj a b => ?_, h2, h3, h4, h5, ?_⟩, ?_, ?_⟩
  · simp only [Function.update_apply, if_neg a, if_neg b]; exact h1 j hj a b
  · exact ⟨Or.inr (by simp [Function.update_apply, hv]), by simp [Function.update_apply]⟩
  · simp [Function.update_apply]
  · simp [Function.update_apply]

theorem rt_insens_app {bs : List ℕ} {o lo b : ℕ} {f : Config → ENNReal} (hf : Insens bs [o] lo f)
    {x y : Config} (hN : ∀ j, j / 100 ∉ bs → y.N j = x.N j)
    (hLA : ∀ j, j / 100 ∉ bs → y.L j = x.L j ∧ y.A j = x.A j)
    (hM : ∀ a, a < lo → y.Lm a = x.Lm a ∧ y.Nm a = x.Nm a ∧ y.Am a = x.Am a) (hy : y.N o = b) :
    f y = f (setN x o b) := by
  apply hf
  refine ⟨fun j hj => ?_, fun j hj => hLA j hj, fun a ha => hM a ha⟩
  show y.N j = Function.update x.N o b j
  rw [Function.update_apply]
  split_ifs with h
  · rw [h]; exact hy
  · rcases hj with hj | hj
    · exact hN j hj
    · exact absurd (List.mem_singleton.1 hj) h

theorem rt_QI_f {Δ lb : ℕ} {f : Config → ENNReal} (hf : Insens bsQ [901] (fb Δ 1) f)
    {x c1 w : Config} (hfr : ∀ j, j / 100 ≠ 9 → c1.N j = x.N j ∧ c1.L j = x.L j ∧ c1.A j = x.A j)
    (hmem : MemEq x c1) (h : QI Δ lb c1 w) {b : ℕ} (hb : w.N 901 = b) :
    f w = f (setN x 901 b) := by
  obtain ⟨h1, h2, h3, -, -, -⟩ := h
  have hsub : ∀ b ∈ bsFac, b ∈ bsQ := by decide
  have k9 : ∀ j, j / 100 ∉ bsQ → j / 100 ≠ 9 := fun j hj e => hj (by rw [e]; decide)
  have kF : ∀ j, j / 100 ∉ bsQ → j / 100 ∉ bsFac := fun j hj e => hj (hsub _ e)
  refine rt_insens_app hf (fun j hj => ?_) (fun j hj => ?_) (fun a ha => ?_) hb
  · have a1 : j ≠ 901 := by rintro rfl; exact hj (by decide)
    have a2 : j ≠ 915 := by rintro rfl; exact hj (by decide)
    rw [h1 j (kF j hj) a1 a2, (hfr j (k9 j hj)).1]
  · rw [(h2 j (kF j hj)).1, (h2 j (kF j hj)).2, (hfr j (k9 j hj)).2.1, (hfr j (k9 j hj)).2.2]
    exact ⟨rfl, rfl⟩
  · obtain ⟨m1, m2, m3⟩ := h3 a ha
    rw [m1, m2, m3, hmem.1, hmem.2.1, hmem.2.2]
    exact ⟨rfl, rfl, rfl⟩

theorem rt_params_of {Δ : ℕ} {lam : ℚ} {x y : Config} (hP : ParamsOK Δ lam x)
    (h : ∀ j, j < 16 → y.N j = x.N j) : ParamsOK Δ lam y := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := hP
  exact ⟨(h _ (by decide)).trans a0, (h _ (by decide)).trans a1, (h _ (by decide)).trans a2,
    (h _ (by decide)).trans a3, (h _ (by decide)).trans a4, (h _ (by decide)).trans a5,
    (h _ (by decide)).trans a6, (h _ (by decide)).trans a7, (h _ (by decide)).trans a8,
    (h _ (by decide)).trans a9, (h _ (by decide)).trans a10, (h _ (by decide)).trans a11⟩

theorem rt_ctxOf_one (Δ : ℕ) (c : Config) (n : ℕ) (hn : c.Nm 1 = n + 1) :
    ctxOf Δ c 1 = c.Lm 0 :: (List.range n).map (fun j => c.Lm (1 + j)) := by
  simp [ctxOf, frCtx, frCur, frV, fb, oCur, hn]

theorem rt_bern_call {bern : Stmt} {C : ℕ → ℕ} (hB : BernOK bern C) {O : Oracle} {Δ lb : ℕ}
    (hO : OracleOK O Δ lb) {y : Config} (hl : LabOK lb y) (h1 : y.N 400 ≤ y.N 401)
    (h2 : 0 < y.N 401) {t : Stmt} {G : Config → ENNReal} {A1 A0 : ENNReal}
    (hleaf : ∀ c', RegFrame [bBern] [] y c' → MemEq y c' → c'.N 402 ≤ 1 → LabOK lb c' →
      Ep O noExt t G c' ≤ if c'.N 402 = 1 then A1 else A0) :
    Ep O noExt (.seq bern t) G y ≤
      (y.N 400 : ENNReal) / (y.N 401 : ENNReal) * A1 +
        ((y.N 401 - y.N 400 : ℕ) : ENNReal) / (y.N 401 : ENNReal) * A0 := by
  obtain ⟨hall, hlaw, -⟩ := hB O y h1 h2
  exact rt_call_le
    (P := fun c' => (RegFrame [bBern] [] y c' ∧ MemEq y c' ∧ c'.N (blk bBern 2) ≤ 1) ∧ LabOK lb c')
    (bs := [bBern]) (outs := [blk bBern 2]) (lo := 0) (out := 402) (by decide)
    (fun n => AllDone_and (hall n) (rt_lab_alldone hO bern n y hl)) (fun F hF => hlaw 0 F hF)
    (fun c' hc' => hleaf c' hc'.1.1 hc'.1.2.1 hc'.1.2.2 hc'.2)

noncomputable def QH (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (v0 : I.vertices) (lb : ℕ)
    (x : Config) (i : ℕ) : Prop :=
  ParamsOK Δ lam x ∧ LabOK lb x ∧ RF Δ lam I v0 x ∧ x.N 900 = i ∧ i < (rtOns I v0).length ∧
    x.Nm 1 = i + 1

noncomputable def QC (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (v0 : I.vertices) (i : ℕ)
    (x c1 : Config) : Prop :=
  c1.N 902 = rtr Δ lam I v0 i ∧ c1.N 903 = scaleS (kP Δ lam) (rtr Δ lam I v0 i) ∧
  c1.L 900 = (rtU I v0 i).val ∧
  c1.N 904 = EDv Δ lam * 2 ^ kP Δ lam ∧
  c1.N 907 = EDv Δ lam * 2 ^ kP Δ lam + EDv Δ lam * rtr Δ lam I v0 i +
    ENv Δ lam * scaleS (kP Δ lam) (rtr Δ lam I v0 i) ∧
  c1.N 908 = EDv Δ lam * rtr Δ lam I v0 i - ENv Δ lam * scaleS (kP Δ lam) (rtr Δ lam I v0 i) ∧
  c1.N 909 = EDv Δ lam * rtr Δ lam I v0 i + ENv Δ lam * scaleS (kP Δ lam) (rtr Δ lam I v0 i) ∧
  c1.N 915 = 0 ∧
  (∀ j, j / 100 ≠ 9 → c1.N j = x.N j ∧ c1.L j = x.L j ∧ c1.A j = x.A j) ∧
  c1.result = x.result ∧ MemEq x c1

theorem q_setup' (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (v0 : I.vertices) (lb : ℕ)
    (hs : Standing Δ lam) (hI : ValidInput I Δ) (hv0 : v0 ∉ ctxD I []) (x : Config) (i : ℕ)
    (hH : QH Δ lam I v0 lb x i) :
    QC Δ lam I v0 i x (qSetup.foldl (exec I.oracle (fun _ => false) noExt) x) ∧
      DCost x (qSetup.foldl (exec I.oracle (fun _ => false) noExt) x) (19 * Ch (Vq Δ lam))
        (19 * (Ch (Vq Δ lam) + lb)) := by
  obtain ⟨hP, hL, hRF, hx, hi, -⟩ := hH
  obtain ⟨a1, a2, a3, a4, -, -, a7, a8, a9, a10, a11, a12, a13, a14⟩ :=
    q_setup Δ lam I v0 lb hs hI hv0 x i hP hL hRF hx hi
  exact ⟨⟨a1, a2, a3, a4, a7, a8, a9, a10, a11, a12, a13⟩, a14⟩

open Classical in

noncomputable def qX (Δ lb : ℕ) (c1 : Config) (V : ENNReal) (f : Config → ENNReal)
    (y : Config) : ENNReal :=
  if y.N 915 = 0 then (if QI Δ lb c1 y then V else ⊤) else f (jmpC (Cond.after (.njz 915) y))

noncomputable def zzOf (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (v0 : I.vertices) (i : ℕ) : ℝ :=
  zOf (etaQ Δ lam) (kP Δ lam) (rtr Δ lam I v0 i) (rtR lam I v0 i)

theorem q_fac_pre (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (v0 : I.vertices) (lb : ℕ)
    (hI : ValidInput I Δ) (hO : OracleOK I.oracle Δ lb)
    (x c1 : Config) (i : ℕ) (hH : QH Δ lam I v0 lb x i) (hC : QC Δ lam I v0 i x c1)
    (z : Config) (hz : QI Δ lb c1 z) :
    QI Δ lb c1 (qFacIn.foldl (exec I.oracle (fun _ => false) noExt) z) ∧
    (qFacIn.foldl (exec I.oracle (fun _ => false) noExt) z).N 915 = z.N 915 ∧
    (qFacIn.foldl (exec I.oracle (fun _ => false) noExt) z).N (blk bFac 0) = 1 ∧
    (qFacIn.foldl (exec I.oracle (fun _ => false) noExt) z).L (blk bFac 0) = (rtU I v0 i).val ∧
    (qFacIn.foldl (exec I.oracle (fun _ => false) noExt) z).N (blk bFac 1) = rtr Δ lam I v0 i ∧
    (qFacIn.foldl (exec I.oracle (fun _ => false) noExt) z).N (blk bFac 2) =
      scaleS (kP Δ lam) (rtr Δ lam I v0 i) ∧
    ParamsOK Δ lam (qFacIn.foldl (exec I.oracle (fun _ => false) noExt) z) ∧
    LabOK lb (qFacIn.foldl (exec I.oracle (fun _ => false) noExt) z) ∧
    (qFacIn.foldl (exec I.oracle (fun _ => false) noExt) z).Nm 1 = i + 1 ∧
    (qFacIn.foldl (exec I.oracle (fun _ => false) noExt) z).Lm 0 = v0.val ∧
    (∀ j < i, (qFacIn.foldl (exec I.oracle (fun _ => false) noExt) z).Lm (1 + j) =
      (rtU I v0 j).val) := by
  obtain ⟨hP, hL, hRF, hx, hi, hcur⟩ := hH
  obtain ⟨c902, c903, c900, -, -, -, -, -, cfr, -, cmem⟩ := hC
  have hQ4 := rt_QI_fold (O := I.oracle) hO qFacIn (by decide) (by decide) (by decide) (by decide)
    (by decide) hz
  have hfr := rt_fold_frame (O := I.oracle) (ω := fun _ => false) (ξ := noExt) qFacIn (by decide) z
  have hlen := rt_d_le Δ I v0 hI
  have z900 : z.L 900 = c1.L 900 := (hz.2.1 900 (by decide)).1
  have z902 : z.N 902 = c1.N 902 := hz.1 902 (by decide) (by decide) (by decide)
  have z903 : z.N 903 = c1.N 903 := hz.1 903 (by decide) (by decide) (by decide)
  have v800 : (qFacIn.foldl (exec I.oracle (fun _ => false) noExt) z).N 800 = 1 := by
    simp [qFacIn, exec, Config.next, Config.charge, Function.update_apply]
  have vL : (qFacIn.foldl (exec I.oracle (fun _ => false) noExt) z).L 800 = (rtU I v0 i).val := by
    simp [qFacIn, exec, Config.next, Config.charge, Function.update_apply, z900, c900]
  have v801 : (qFacIn.foldl (exec I.oracle (fun _ => false) noExt) z).N 801 =
      rtr Δ lam I v0 i := by
    simp [qFacIn, exec, Config.next, Config.charge, Function.update_apply, z902, c902]
  have v802 : (qFacIn.foldl (exec I.oracle (fun _ => false) noExt) z).N 802 =
      scaleS (kP Δ lam) (rtr Δ lam I v0 i) := by
    simp [qFacIn, exec, Config.next, Config.charge, Function.update_apply, z903, c903]
  generalize qFacIn.foldl (exec I.oracle (fun _ => false) noExt) z = y4 at *
  have hfb : ∀ a, a < 4 * Δ + 8 → y4.Lm a = x.Lm a ∧ y4.Nm a = x.Nm a := by
    intro a ha
    obtain ⟨m1, m2, -⟩ := hQ4.2.2.1 a (by simp only [fb, fsz]; omega)
    exact ⟨m1.trans (congrFun cmem.1 a), m2.trans (congrFun cmem.2.1 a)⟩
  refine ⟨hQ4, hfr.1 915 (by decide), v800, vL, v801, v802, ?_, hQ4.2.2.2.2.1, ?_, ?_, ?_⟩
  · refine rt_params_of hP (fun j hj => ?_)
    have hj0 : j / 100 = 0 := Nat.div_eq_of_lt (by omega)
    rw [hfr.1 j (by simp [qFacIn, wN]; omega),
      hz.1 j (by rw [hj0]; decide) (by omega) (by omega), (cfr j (by omega)).1]
  · exact (hfb 1 (by omega)).2.trans hcur
  · exact (hfb 0 (by omega)).1.trans hRF.1
  · intro j hj
    exact (hfb (1 + j) (by omega)).1.trans (hRF.2.2 j (by omega)).1

theorem q3_law (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (v0 : I.vertices) (lb : ℕ)
    (hs : Standing Δ lam) (hI : ValidInput I Δ) (hO : OracleOK I.oracle Δ lb)
    (hv0 : v0 ∉ ctxD I []) {fac : Stmt} {Kf : ℕ} (hF : FacOK Δ lam fac Kf)
    (x c1 : Config) (i : ℕ) (hH : QH Δ lam I v0 lb x i) (hC : QC Δ lam I v0 i x c1)
    (G : Config → ENNReal) (F0 V : ENNReal)
    (hG0 : ∀ w, QI Δ lb c1 w → w.N 915 = 1 → w.N 901 = 0 → G (jmpC w) ≤ F0)
    (hGV : ∀ w, QI Δ lb c1 w → w.N 915 = 0 → G w ≤ V)
    (z : Config) (hz : QI Δ lb c1 z) (hz15 : z.N 915 = 0) :
    Ep I.oracle noExt (qQ3 fac) G z ≤
      ENNReal.ofReal ((1 + zzOf Δ lam I v0 i) / 2) * F0 +
        ENNReal.ofReal ((1 - zzOf Δ lam I v0 i) / 2) * V := by
  have hi : i < (rtOns I v0).length := hH.2.2.2.2.1
  have hlen := rt_d_le Δ I v0 hI
  obtain ⟨hQ4, h915, h800, h800L, h801, h802, hPar, hLab, hcur, hv, hus⟩ :=
    q_fac_pre Δ lam I v0 lb hI hO x c1 i hH hC z hz
  unfold qQ3
  rw [Ep_dexec_seq (rt_dexec_insSeq qFacIn (rt_noflip qFacIn (by decide)) z)]
  generalize qFacIn.foldl (exec I.oracle (fun _ => false) noExt) z = y4 at *
  have hch := rt_child Δ lam I v0 hs hI hv0 i hi
  have hu : y4.L (blk bFac 0) ∈ I.vertices := by rw [h800L]; exact (rtU I v0 i).2
  have hU4 : (⟨y4.L (blk bFac 0), hu⟩ : I.vertices) = rtU I v0 i := Subtype.ext h800L
  have hctx : ctxOf Δ y4 (y4.N (blk bFac 0)) =
      v0.val :: (List.range i).map (fun j => (rtU I v0 j).val) := by
    rw [h800, rt_ctxOf_one Δ y4 i hcur, hv,
      List.map_congr_left (fun j hj => hus j (List.mem_range.1 hj))]
  have hD4 : ctxD I (ctxOf Δ y4 (y4.N (blk bFac 0))) = rtD I v0 i := by
    rw [hctx]; exact hch.2.2.1
  obtain ⟨hall, hlaw, -⟩ := hF I lb y4 hu hI hO hLab hPar
    (by
      intro j' hj'
      rw [h800] at hj'
      obtain rfl : j' = 0 := by omega
      simp only [frCur, fb, mul_zero, zero_add, oCur]
      rw [hcur]; omega)
    (by rw [hD4, hU4]; exact hch.1)
    (by rw [hD4, hU4]; exact hch.2.1)
    (by rw [hD4, hU4, h801]; rfl)
    (by rw [h802, h801])
  have hlaw' : ∀ F, Insens bsFac [blk bFac 3] (fb Δ 1) F →
      Ep I.oracle noExt fac F y4 ≤
        ENNReal.ofReal ((1 + zzOf Δ lam I v0 i) / 2) * F (setN y4 803 1) +
          ENNReal.ofReal ((1 - zzOf Δ lam I v0 i) / 2) * F (setN y4 803 0) := by
    intro F hFi
    have h := hlaw F (by rw [h800]; exact hFi)
    have hzz : zOf (etaQ Δ lam) (kP Δ lam) (y4.N (blk bFac 1)) (deletionOdds I.graph (lam : ℝ)
        (ctxD I (ctxOf Δ y4 (y4.N (blk bFac 0)))) ⟨y4.L (blk bFac 0), hu⟩) =
        zzOf Δ lam I v0 i := by
      rw [hD4, hU4, h801]; rfl
    rw [hzz] at h
    exact h
  refine rt_call_le (P := fun c' => (RegFrame bsFac [] y4 c' ∧
      MemBelow (fb Δ (y4.N (blk bFac 0))) y4 c' ∧ c'.N (blk bFac 3) ≤ 1) ∧ LabOK lb c')
    (bs := bsFac) (outs := [blk bFac 3]) (lo := fb Δ 1) (out := 803) (by decide)
    (fun n => AllDone_and (hall n) (rt_lab_alldone hO _ n y4 hLab)) hlaw' ?_
  rintro c' ⟨⟨hR, hM, h803⟩, hl⟩
  rw [h800] at hM
  have hQ' : QI Δ lb c1 c' := rt_QI_fac hQ4 hR hM hl
  have h915' : c'.N 915 = 0 := by rw [hR.1 915 (by decide) (by simp), h915, hz15]
  rw [Ep_ite]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h803 with h0 | h1
  · have h0' : c'.N 803 = 0 := h0
    have hh : (Cond.njz 803).holds c' = true := by simp [Cond.holds, h0']
    rw [if_pos hh, rt_Ep_skip, if_neg (by omega)]
    exact hGV _ hQ' h915'
  · have h1' : c'.N 803 = 1 := h1
    have hh : (Cond.njz 803).holds c' = false := by simp [Cond.holds, h1']
    rw [if_neg (by rw [hh]; decide), if_pos h1']
    obtain ⟨hw, hw15, hw901⟩ :=
      rt_QI_qset (O := I.oracle) (y := Cond.after (.njz 803) c') hQ' 0 (by norm_num)
    rw [DExec.Ep_eq (rt_dexec_insSeq (qSet 0) (rt_noflip (qSet 0) (by decide)) _)]
    exact hG0 _ hw hw15 hw901

theorem q2_law {bern fac : Stmt} {C : ℕ → ℕ} (hB : BernOK bern C) {Δ lb : ℕ} {O : Oracle}
    (hO : OracleOK O Δ lb) {c1 : Config} (h89 : c1.N 908 ≤ c1.N 909) (h9 : 0 < c1.N 909)
    (G : Config → ENNReal) (F0 A3 : ENNReal)
    (hG0 : ∀ w, QI Δ lb c1 w → w.N 915 = 1 → w.N 901 = 0 → G (jmpC w) ≤ F0)
    (h3 : ∀ z, QI Δ lb c1 z → z.N 915 = 0 → Ep O noExt (qQ3 fac) G z ≤ A3)
    (z : Config) (hz : QI Δ lb c1 z) (hz15 : z.N 915 = 0) :
    Ep O noExt (qQ2 bern fac) G z ≤
      (c1.N 908 : ENNReal) / (c1.N 909 : ENNReal) * F0 +
        ((c1.N 909 - c1.N 908 : ℕ) : ENNReal) / (c1.N 909 : ENNReal) * A3 := by
  have hQ := rt_QI_fold (O := O) hO [.ncopy 400 908, .ncopy 401 909] (by decide) (by decide)
    (by decide) (by decide) (by decide) hz
  have v400 : ([Instr.ncopy 400 908, .ncopy 401 909].foldl (exec O (fun _ => false) noExt) z).N 400
      = c1.N 908 := by
    simp [exec, Config.next, Config.charge, Function.update_apply,
      hz.1 908 (by decide) (by decide) (by decide)]
  have v401 : ([Instr.ncopy 400 908, .ncopy 401 909].foldl (exec O (fun _ => false) noExt) z).N 401
      = c1.N 909 := by
    simp [exec, Config.next, Config.charge, Function.update_apply,
      hz.1 909 (by decide) (by decide) (by decide)]
  have v915 : ([Instr.ncopy 400 908, .ncopy 401 909].foldl (exec O (fun _ => false) noExt) z).N 915
      = 0 := by
    simp [exec, Config.next, Config.charge, Function.update_apply, hz15]
  unfold qQ2
  rw [Ep_dexec_seq (rt_dexec_insSeq [.ncopy 400 908, .ncopy 401 909]
    (rt_noflip [.ncopy 400 908, .ncopy 401 909] (by decide)) z)]
  generalize [Instr.ncopy 400 908, .ncopy 401 909].foldl (exec O (fun _ => false) noExt) z = y3
    at hQ v400 v401 v915
  rw [← v400, ← v401]
  refine rt_bern_call hB hO hQ.2.2.2.2.1 (by rw [v400, v401]; exact h89) (by rw [v401]; exact h9) ?_
  intro c' hR hM h402 hl
  have hQ' := rt_QI_bern hQ hR hM hl
  have h915 : c'.N 915 = 0 := by rw [hR.1 915 (by decide) (by simp), v915]
  rw [Ep_ite]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h402 with h0 | h1
  · have hh : (Cond.njz 402).holds c' = true := by simp [Cond.holds, h0]
    rw [if_pos hh, if_neg (by omega)]
    exact h3 _ hQ' h915
  · have hh : (Cond.njz 402).holds c' = false := by simp [Cond.holds, h1]
    rw [if_neg (by rw [hh]; decide), if_pos h1]
    obtain ⟨hw, hw15, hw901⟩ :=
      rt_QI_qset (O := O) (y := Cond.after (.njz 402) c') hQ' 0 (by norm_num)
    rw [DExec.Ep_eq (rt_dexec_insSeq (qSet 0) (rt_noflip (qSet 0) (by decide)) _)]
    exact hG0 _ hw hw15 hw901

theorem qbody_law {bern fac : Stmt} {C : ℕ → ℕ} (hB : BernOK bern C) {Δ lb : ℕ} {O : Oracle}
    (hO : OracleOK O Δ lb) {c1 : Config} (h47 : c1.N 904 ≤ c1.N 907) (h7 : 0 < c1.N 907)
    (G : Config → ENNReal) (F1 A2 : ENNReal)
    (hG1 : ∀ w, QI Δ lb c1 w → w.N 915 = 1 → w.N 901 = 1 → G (jmpC w) ≤ F1)
    (h2 : ∀ z, QI Δ lb c1 z → z.N 915 = 0 → Ep O noExt (qQ2 bern fac) G z ≤ A2)
    (y : Config) (hy : QI Δ lb c1 y) (hy15 : y.N 915 = 0) :
    Ep O noExt (qBody bern fac) G y ≤
      (c1.N 904 : ENNReal) / (c1.N 907 : ENNReal) * F1 +
        ((c1.N 907 - c1.N 904 : ℕ) : ENNReal) / (c1.N 907 : ENNReal) * A2 := by
  have hQ := rt_QI_fold (O := O) hO [.ncopy 400 904, .ncopy 401 907] (by decide) (by decide)
    (by decide) (by decide) (by decide) hy
  have v400 : ([Instr.ncopy 400 904, .ncopy 401 907].foldl (exec O (fun _ => false) noExt) y).N 400
      = c1.N 904 := by
    simp [exec, Config.next, Config.charge, Function.update_apply,
      hy.1 904 (by decide) (by decide) (by decide)]
  have v401 : ([Instr.ncopy 400 904, .ncopy 401 907].foldl (exec O (fun _ => false) noExt) y).N 401
      = c1.N 907 := by
    simp [exec, Config.next, Config.charge, Function.update_apply,
      hy.1 907 (by decide) (by decide) (by decide)]
  have v915 : ([Instr.ncopy 400 904, .ncopy 401 907].foldl (exec O (fun _ => false) noExt) y).N 915
      = 0 := by
    simp [exec, Config.next, Config.charge, Function.update_apply, hy15]
  unfold qBody
  rw [Ep_dexec_seq (rt_dexec_insSeq [.ncopy 400 904, .ncopy 401 907]
    (rt_noflip [.ncopy 400 904, .ncopy 401 907] (by decide)) y)]
  generalize [Instr.ncopy 400 904, .ncopy 401 907].foldl (exec O (fun _ => false) noExt) y = y2
    at hQ v400 v401 v915
  rw [← v400, ← v401]
  refine rt_bern_call hB hO hQ.2.2.2.2.1 (by rw [v400, v401]; exact h47) (by rw [v401]; exact h7) ?_
  intro c' hR hM h402 hl
  have hQ' := rt_QI_bern hQ hR hM hl
  have h915 : c'.N 915 = 0 := by rw [hR.1 915 (by decide) (by simp), v915]
  rw [Ep_ite]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h402 with h0 | h1
  · have hh : (Cond.njz 402).holds c' = true := by simp [Cond.holds, h0]
    rw [if_pos hh, if_neg (by omega)]
    exact h2 _ hQ' h915
  · have hh : (Cond.njz 402).holds c' = false := by simp [Cond.holds, h1]
    rw [if_neg (by rw [hh]; decide), if_pos h1]
    obtain ⟨hw, hw15, hw901⟩ :=
      rt_QI_qset (O := O) (y := Cond.after (.njz 402) c') hQ' 1 (by norm_num)
    rw [DExec.Ep_eq (rt_dexec_insSeq (qSet 1) (rt_noflip (qSet 1) (by decide)) _)]
    exact hG1 _ hw hw15 hw901

theorem rt_q_combine (a b c d e g q h q' h' : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hg : 0 ≤ g) (hq : 0 ≤ q) (hh : 0 ≤ h)
    (h1 : a + b * d * g * q ≤ q') (h0 : b * c + b * d * e + b * d * g * h ≤ h')
    (F1 F0 : ENNReal) :
    ENNReal.ofReal a * F1 + ENNReal.ofReal b * (ENNReal.ofReal c * F0 + ENNReal.ofReal d *
      (ENNReal.ofReal e * F0 + ENNReal.ofReal g * (ENNReal.ofReal q * F1 + ENNReal.ofReal h * F0)))
      ≤ ENNReal.ofReal q' * F1 + ENNReal.ofReal h' * F0 := by
  have hbd : 0 ≤ b * d := mul_nonneg hb hd
  have hbdg : 0 ≤ b * d * g := mul_nonneg hbd hg
  have hbc : 0 ≤ b * c := mul_nonneg hb hc
  have hbde : 0 ≤ b * d * e := mul_nonneg hbd he
  have hbdgq : 0 ≤ b * d * g * q := mul_nonneg hbdg hq
  have hbdgh : 0 ≤ b * d * g * h := mul_nonneg hbdg hh
  have E1 : ENNReal.ofReal (a + b * d * g * q) = ENNReal.ofReal a +
      ENNReal.ofReal b * ENNReal.ofReal d * ENNReal.ofReal g * ENNReal.ofReal q := by
    rw [ENNReal.ofReal_add ha hbdgq, ENNReal.ofReal_mul hbdg, ENNReal.ofReal_mul hbd,
      ENNReal.ofReal_mul hb]
  have E0 : ENNReal.ofReal (b * c + b * d * e + b * d * g * h) =
      ENNReal.ofReal b * ENNReal.ofReal c + ENNReal.ofReal b * ENNReal.ofReal d * ENNReal.ofReal e +
        ENNReal.ofReal b * ENNReal.ofReal d * ENNReal.ofReal g * ENNReal.ofReal h := by
    rw [ENNReal.ofReal_add (add_nonneg hbc hbde) hbdgh, ENNReal.ofReal_add hbc hbde,
      ENNReal.ofReal_mul hbdg, ENNReal.ofReal_mul hbd, ENNReal.ofReal_mul hbd,
      ENNReal.ofReal_mul hb, ENNReal.ofReal_mul hb]
  calc _ = ENNReal.ofReal (a + b * d * g * q) * F1 +
        ENNReal.ofReal (b * c + b * d * e + b * d * g * h) * F0 := by rw [E1, E0]; ring
    _ ≤ _ := by
      gcongr
      all_goals first | exact h1 | exact h0

theorem rt_q_alg (A B C : ℕ) (hA : 0 < A) (hC : 0 < C) (hCB : C ≤ B) (R z : ℝ) (hR : 0 ≤ R)
    (hz : (C : ℝ) * z = A * R - B) (hz1 : -1 ≤ z) (hz2 : z ≤ 1) (F1 F0 : ENNReal) :
    (A : ENNReal) / ((A + B + C : ℕ) : ENNReal) * F1 +
      ((A + B + C - A : ℕ) : ENNReal) / ((A + B + C : ℕ) : ENNReal) *
        (((B - C : ℕ) : ENNReal) / ((B + C : ℕ) : ENNReal) * F0 +
          ((B + C - (B - C) : ℕ) : ENNReal) / ((B + C : ℕ) : ENNReal) *
            (ENNReal.ofReal ((1 + z) / 2) * F0 + ENNReal.ofReal ((1 - z) / 2) *
              (ENNReal.ofReal (1 / (1 + R)) * F1 + ENNReal.ofReal (R / (1 + R)) * F0))) ≤
    ENNReal.ofReal (1 / (1 + R)) * F1 + ENNReal.ofReal (R / (1 + R)) * F0 := by
  have e1 : A + B + C - A = B + C := by omega
  have e2 : B + C - (B - C) = 2 * C := by omega
  rw [e1, e2, rt_div_ofReal A (A + B + C) (by omega), rt_div_ofReal (B + C) (A + B + C) (by omega),
    rt_div_ofReal (B - C) (B + C) (by omega), rt_div_ofReal (2 * C) (B + C) (by omega)]
  have hAr : (0 : ℝ) < A := by exact_mod_cast hA
  have hCr : (0 : ℝ) < C := by exact_mod_cast hC
  have hCBr : (C : ℝ) ≤ B := by exact_mod_cast hCB
  have hz' : z = (A * R - B) / C := by field_simp; linarith
  subst hz'
  have n1 : (A : ℝ) + B + C ≠ 0 := by linarith
  have n2 : (B : ℝ) + C ≠ 0 := by linarith
  have n3 : (C : ℝ) ≠ 0 := by linarith
  have n4 : (1 : ℝ) + R ≠ 0 := by linarith
  apply rt_q_combine
  · positivity
  · positivity
  · positivity
  · positivity
  · linarith
  · linarith
  · exact div_nonneg zero_le_one (by linarith)
  · exact div_nonneg hR (by linarith)
  · apply le_of_eq
    push_cast [Nat.cast_sub hCB]
    field_simp
    ring
  · apply le_of_eq
    push_cast [Nat.cast_sub hCB]
    field_simp
    ring

theorem q_law (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (v0 : I.vertices) (lb : ℕ)
    (hs : Standing Δ lam) (hI : ValidInput I Δ) (hO : OracleOK I.oracle Δ lb)
    (hv0 : v0 ∉ ctxD I []) {bern fac : Stmt} {C : ℕ → ℕ} {Kf : ℕ} (hB : BernOK bern C)
    (hF : FacOK Δ lam fac Kf) (x : Config) (i : ℕ) (hH : QH Δ lam I v0 lb x i)
    (f : Config → ENNReal) (hf : Insens bsQ [901] (fb Δ 1) f) :
    Ep I.oracle noExt (qcoinCode bern fac) f x ≤
      ENNReal.ofReal (1 / (1 + rtR lam I v0 i)) * f (setN x 901 1) +
        ENNReal.ofReal (rtR lam I v0 i / (1 + rtR lam I v0 i)) * f (setN x 901 0) := by
  obtain ⟨hC, -⟩ := q_setup' Δ lam I v0 lb hs hI hv0 x i hH
  have hi : i < (rtOns I v0).length := hH.2.2.2.2.1
  have hL1 := rt_lab_fold hO qSetup x hH.2.1
  unfold qcoinCode
  rw [Ep_dexec_seq (rt_dexec_insSeq qSetup (rt_noflip qSetup (by decide)) x)]
  generalize qSetup.foldl (exec I.oracle (fun _ => false) noExt) x = c1 at hC hL1 ⊢
  obtain ⟨c902, c903, c900, c904, c907, c908, c909, c915, cfr, cres, cmem⟩ := id hC
  have hch := rt_child Δ lam I v0 hs hI hv0 i hi
  have hcn := center_nums Δ lam hs (rtr Δ lam I v0 i) hch.2.2.2.1
  have hcs := center_scale Δ lam hs (rtr Δ lam I v0 i) hch.2.2.2.1
  have hpf := params_facts Δ lam hs
  obtain ⟨hEN0, hED0⟩ := etaND_pos Δ lam hs
  have hEDv : 0 < EDv Δ lam := hED0
  have hENv : 0 < ENv Δ lam := hEN0
  have hSpos : 0 < scaleS (kP Δ lam) (rtr Δ lam I v0 i) := hcn.1
  have hrpos : 0 < rtr Δ lam I v0 i := hcn.2.1
  have hCB : ENv Δ lam * scaleS (kP Δ lam) (rtr Δ lam I v0 i) ≤ EDv Δ lam * rtr Δ lam I v0 i :=
    hcn.2.2.1
  have hRnn : (0 : ℝ) ≤ rtR lam I v0 i :=
    le_trans (by exact_mod_cast hpf.2.2.1.le) hch.2.2.2.2.2.1
  have hE : ((etaDQ (etaQ Δ lam) (kP Δ lam) (rtr Δ lam I v0 i) : ℚ) : ℝ) =
      ((ENv Δ lam * scaleS (kP Δ lam) (rtr Δ lam I v0 i) : ℕ) : ℝ) /
        ((EDv Δ lam * 2 ^ kP Δ lam : ℕ) : ℝ) := by
    rw [← hcn.2.2.2.2.2]; unfold ENv EDv; push_cast; ring
  have hENr : (ENv Δ lam : ℝ) ≠ 0 := by exact_mod_cast hENv.ne'
  have hEDr : (EDv Δ lam : ℝ) ≠ 0 := by exact_mod_cast hEDv.ne'
  have hSr : (scaleS (kP Δ lam) (rtr Δ lam I v0 i) : ℝ) ≠ 0 := by exact_mod_cast hSpos.ne'
  have hz : ((ENv Δ lam * scaleS (kP Δ lam) (rtr Δ lam I v0 i) : ℕ) : ℝ) * zzOf Δ lam I v0 i =
      ((EDv Δ lam * 2 ^ kP Δ lam : ℕ) : ℝ) * rtR lam I v0 i -
        ((EDv Δ lam * rtr Δ lam I v0 i : ℕ) : ℝ) := by
    unfold zzOf zOf
    rw [hE]
    push_cast
    field_simp
  have hzabs : |zzOf Δ lam I v0 i| ≤ 1 := by
    have hδ : ((deltaQ Δ lam : ℚ) : ℝ) ≤
        ((etaDQ (etaQ Δ lam) (kP Δ lam) (rtr Δ lam I v0 i) : ℚ) : ℝ) := by exact_mod_cast hcs.2.1
    have hδ0 : (0 : ℝ) < ((deltaQ Δ lam : ℚ) : ℝ) := by exact_mod_cast hpf.2.2.2.2.2.1
    have hpos : (0 : ℝ) < ((etaDQ (etaQ Δ lam) (kP Δ lam) (rtr Δ lam I v0 i) : ℚ) : ℝ) := by
      linarith
    unfold zzOf zOf
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    linarith [hch.2.2.2.2.1]
  have h47 : c1.N 904 ≤ c1.N 907 := by rw [c904, c907]; omega
  have h7 : 0 < c1.N 907 := by
    rw [c907]; have := Nat.mul_pos hEDv (Nat.two_pow_pos (kP Δ lam)); omega
  have h89 : c1.N 908 ≤ c1.N 909 := by rw [c908, c909]; omega
  have h9 : 0 < c1.N 909 := by rw [c909]; have := Nat.mul_pos hEDv hrpos; omega
  have hQ1 : QI Δ lb c1 c1 := ⟨fun j _ _ _ => rfl, fun j _ => ⟨rfl, rfl⟩, fun a _ => ⟨rfl, rfl, rfl⟩,
    rfl, hL1, Or.inl c915, by omega⟩
  set F1 := f (setN x 901 1) with hF1
  set F0 := f (setN x 901 0) with hF0
  set V := ENNReal.ofReal (1 / (1 + rtR lam I v0 i)) * F1 +
    ENNReal.ofReal (rtR lam I v0 i / (1 + rtR lam I v0 i)) * F0 with hV
  have hG1 : ∀ w, QI Δ lb c1 w → w.N 915 = 1 → w.N 901 = 1 →
      (fun c => qX Δ lb c1 V f (jmpC c)) (jmpC w) ≤ F1 := by
    intro w hw h15 h1
    show qX Δ lb c1 V f (jmpC (jmpC w)) ≤ F1
    unfold qX
    rw [if_neg (show ¬ (jmpC (jmpC w)).N 915 = 0 by show ¬ w.N 915 = 0; omega)]
    exact (rt_QI_f hf cfr cmem (w := jmpC (Cond.after (.njz 915) (jmpC (jmpC w)))) hw h1).le
  have hG0 : ∀ w, QI Δ lb c1 w → w.N 915 = 1 → w.N 901 = 0 →
      (fun c => qX Δ lb c1 V f (jmpC c)) (jmpC w) ≤ F0 := by
    intro w hw h15 h1
    show qX Δ lb c1 V f (jmpC (jmpC w)) ≤ F0
    unfold qX
    rw [if_neg (show ¬ (jmpC (jmpC w)).N 915 = 0 by show ¬ w.N 915 = 0; omega)]
    exact (rt_QI_f hf cfr cmem (w := jmpC (Cond.after (.njz 915) (jmpC (jmpC w)))) hw h1).le
  have hGV : ∀ w, QI Δ lb c1 w → w.N 915 = 0 → (fun c => qX Δ lb c1 V f (jmpC c)) w ≤ V := by
    intro w hw h15
    exact le_of_eq (by
      show qX Δ lb c1 V f (jmpC w) = V
      unfold qX
      rw [if_pos (show (jmpC w).N 915 = 0 from h15), if_pos (show QI Δ lb c1 (jmpC w) from hw)])
  refine (Ep_loop_park (.njz 915) (qBody bern fac) f (qX Δ lb c1 V f) ?_ ?_ c1).trans ?_
  · intro y hy
    have hy15 : y.N 915 = 0 := by simpa [Cond.holds] using hy
    by_cases hQ : QI Δ lb c1 y
    · have hXy : qX Δ lb c1 V f y = V := by unfold qX; rw [if_pos hy15, if_pos hQ]
      rw [hXy]
      calc Ep I.oracle noExt (qBody bern fac) (fun c => qX Δ lb c1 V f (jmpC c))
            (Cond.after (.njz 915) y)
          ≤ (c1.N 904 : ENNReal) / (c1.N 907 : ENNReal) * F1 +
            ((c1.N 907 - c1.N 904 : ℕ) : ENNReal) / (c1.N 907 : ENNReal) *
              ((c1.N 908 : ENNReal) / (c1.N 909 : ENNReal) * F0 +
                ((c1.N 909 - c1.N 908 : ℕ) : ENNReal) / (c1.N 909 : ENNReal) *
                  (ENNReal.ofReal ((1 + zzOf Δ lam I v0 i) / 2) * F0 +
                    ENNReal.ofReal ((1 - zzOf Δ lam I v0 i) / 2) * V)) :=
            qbody_law hB hO h47 h7 (fun c => qX Δ lb c1 V f (jmpC c)) F1 _ hG1
              (q2_law hB hO h89 h9 (fun c => qX Δ lb c1 V f (jmpC c)) F0 _ hG0
                (q3_law Δ lam I v0 lb hs hI hO hv0 hF x c1 i hH hC
                  (fun c => qX Δ lb c1 V f (jmpC c)) F0 V hG0 hGV))
              (Cond.after (.njz 915) y) hQ hy15
        _ ≤ V := by
            rw [c904, c907, c908, c909]
            exact rt_q_alg _ _ _ (Nat.mul_pos hEDv (Nat.two_pow_pos _)) (Nat.mul_pos hENv hSpos)
              hCB _ _ hRnn hz (abs_le.1 hzabs).1 (abs_le.1 hzabs).2 F1 F0
    · have hXy : qX Δ lb c1 V f y = ⊤ := by unfold qX; rw [if_pos hy15, if_neg hQ]
      rw [hXy]; exact le_top
  · intro y hy
    have hy15 : y.N 915 ≠ 0 := by simpa [Cond.holds] using hy
    unfold qX
    exact (if_neg hy15).symm.le
  · exact le_of_eq (by unfold qX; rw [if_pos c915, if_pos hQ1])

theorem q_fac_call (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (v0 : I.vertices) (lb : ℕ)
    (hs : Standing Δ lam) (hI : ValidInput I Δ) (hO : OracleOK I.oracle Δ lb)
    (hv0 : v0 ∉ ctxD I []) {fac : Stmt} {Kf : ℕ} (hF : FacOK Δ lam fac Kf)
    (x c1 : Config) (i : ℕ) (hH : QH Δ lam I v0 lb x i) (hC : QC Δ lam I v0 i x c1)
    (z : Config) (hz : QI Δ lb c1 z) :
    QI Δ lb c1 (qFacIn.foldl (exec I.oracle (fun _ => false) noExt) z) ∧
    (qFacIn.foldl (exec I.oracle (fun _ => false) noExt) z).N 915 = z.N 915 ∧
    (∀ n, AllDone (fun c' => (RegFrame bsFac [] (qFacIn.foldl (exec I.oracle (fun _ => false) noExt) z)
        c' ∧ MemBelow (fb Δ 1) (qFacIn.foldl (exec I.oracle (fun _ => false) noExt) z) c' ∧
        c'.N 803 ≤ 1) ∧ LabOK lb c')
      (sem I.oracle noExt fac n (qFacIn.foldl (exec I.oracle (fun _ => false) noExt) z))) ∧
    CostBound I.oracle fac (qFacIn.foldl (exec I.oracle (fun _ => false) noExt) z) (Kf * 4)
      (Kf * (lb + 1) * 4) := by
  have hi : i < (rtOns I v0).length := hH.2.2.2.2.1
  have hlen := rt_d_le Δ I v0 hI
  obtain ⟨hQ4, h915, h800, h800L, h801, h802, hPar, hLab, hcur, hv, hus⟩ :=
    q_fac_pre Δ lam I v0 lb hI hO x c1 i hH hC z hz
  generalize qFacIn.foldl (exec I.oracle (fun _ => false) noExt) z = y4 at *
  have hch := rt_child Δ lam I v0 hs hI hv0 i hi
  have hu : y4.L (blk bFac 0) ∈ I.vertices := by rw [h800L]; exact (rtU I v0 i).2
  have hU4 : (⟨y4.L (blk bFac 0), hu⟩ : I.vertices) = rtU I v0 i := Subtype.ext h800L
  have hctx : ctxOf Δ y4 (y4.N (blk bFac 0)) =
      v0.val :: (List.range i).map (fun j => (rtU I v0 j).val) := by
    rw [h800, rt_ctxOf_one Δ y4 i hcur, hv,
      List.map_congr_left (fun j hj => hus j (List.mem_range.1 hj))]
  have hD4 : ctxD I (ctxOf Δ y4 (y4.N (blk bFac 0))) = rtD I v0 i := by
    rw [hctx]; exact hch.2.2.1
  obtain ⟨hall, -, hcost⟩ := hF I lb y4 hu hI hO hLab hPar
    (by
      intro j' hj'
      rw [h800] at hj'
      obtain rfl : j' = 0 := by omega
      simp only [frCur, fb, mul_zero, zero_add, oCur]
      rw [hcur]; omega)
    (by rw [hD4, hU4]; exact hch.1)
    (by rw [hD4, hU4]; exact hch.2.1)
    (by rw [hD4, hU4, h801]; rfl)
    (by rw [h802, h801])
  refine ⟨hQ4, h915, fun n => ?_, ?_⟩
  · have h := AllDone_and (hall n) (rt_lab_alldone hO fac n y4 hLab)
    rw [h800] at h
    exact h
  · rw [h800] at hcost
    exact hcost

theorem q3_done (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (v0 : I.vertices) (lb : ℕ)
    (hs : Standing Δ lam) (hI : ValidInput I Δ) (hO : OracleOK I.oracle Δ lb)
    (hv0 : v0 ∉ ctxD I []) {fac : Stmt} {Kf : ℕ} (hF : FacOK Δ lam fac Kf)
    (x c1 : Config) (i : ℕ) (hH : QH Δ lam I v0 lb x i) (hC : QC Δ lam I v0 i x c1)
    (z : Config) (hz : QI Δ lb c1 z) (_hz15 : z.N 915 = 0) (m : ℕ) :
    AllDone (QI Δ lb c1) (sem I.oracle noExt (qQ3 fac) m z) := by
  obtain ⟨hQ4, -, hall, -⟩ := q_fac_call Δ lam I v0 lb hs hI hO hv0 hF x c1 i hH hC z hz
  unfold qQ3
  generalize hy4 : qFacIn.foldl (exec I.oracle (fun _ => false) noExt) z = y4 at hQ4 hall
  refine AllDone_seq (fun c => c = y4) _ _ _ m z
    (by rw [← hy4]; exact AllDone_of_DExec (rt_dexec_insSeq qFacIn (rt_noflip qFacIn (by decide)) z) m)
    ?_
  intro c hc
  rw [hc]
  refine AllDone_seq _ _ fac _ m _ (hall m) ?_
  rintro c' ⟨⟨hR, hM, -⟩, hl⟩
  have hQ' := rt_QI_fac hQ4 hR hM hl
  refine AllDone_ite _ _ _ _ m c' (fun _ => AllDone_skip _ m _ hQ') (fun _ => ?_)
  obtain ⟨hw, -, -⟩ := rt_QI_qset (O := I.oracle) (y := Cond.after (.njz 803) c') hQ' 0 (by norm_num)
  exact AllDone_imp (AllDone_of_DExec (rt_dexec_insSeq (qSet 0) (rt_noflip (qSet 0) (by decide)) _) m)
    (fun y hy => by subst hy; exact hw)

theorem q2_done {bern fac : Stmt} {C : ℕ → ℕ} (hB : BernOK bern C) {Δ lb : ℕ} {O : Oracle}
    (hO : OracleOK O Δ lb) {c1 : Config} (h89 : c1.N 908 ≤ c1.N 909) (h9 : 0 < c1.N 909)
    (h3 : ∀ z, QI Δ lb c1 z → z.N 915 = 0 → ∀ m, AllDone (QI Δ lb c1) (sem O noExt (qQ3 fac) m z))
    (z : Config) (hz : QI Δ lb c1 z) (hz15 : z.N 915 = 0) (m : ℕ) :
    AllDone (QI Δ lb c1) (sem O noExt (qQ2 bern fac) m z) := by
  have hQ := rt_QI_fold (O := O) hO [.ncopy 400 908, .ncopy 401 909] (by decide) (by decide)
    (by decide) (by decide) (by decide) hz
  have v400 : ([Instr.ncopy 400 908, .ncopy 401 909].foldl (exec O (fun _ => false) noExt) z).N 400
      = c1.N 908 := by
    simp [exec, Config.next, Config.charge, Function.update_apply,
      hz.1 908 (by decide) (by decide) (by decide)]
  have v401 : ([Instr.ncopy 400 908, .ncopy 401 909].foldl (exec O (fun _ => false) noExt) z).N 401
      = c1.N 909 := by
    simp [exec, Config.next, Config.charge, Function.update_apply,
      hz.1 909 (by decide) (by decide) (by decide)]
  have v915 : ([Instr.ncopy 400 908, .ncopy 401 909].foldl (exec O (fun _ => false) noExt) z).N 915
      = 0 := by
    simp [exec, Config.next, Config.charge, Function.update_apply, hz15]
  unfold qQ2
  generalize hy3 : [Instr.ncopy 400 908, .ncopy 401 909].foldl (exec O (fun _ => false) noExt) z = y3
    at hQ v400 v401 v915
  refine AllDone_seq (fun c => c = y3) _ _ _ m z
    (by rw [← hy3]; exact AllDone_of_DExec (rt_dexec_insSeq [.ncopy 400 908, .ncopy 401 909]
      (rt_noflip [.ncopy 400 908, .ncopy 401 909] (by decide)) z) m) ?_
  intro c hc
  rw [hc]
  obtain ⟨hall, -, -⟩ := hB O y3 (by show y3.N 400 ≤ y3.N 401; rw [v400, v401]; exact h89)
    (by show 0 < y3.N 401; rw [v401]; exact h9)
  refine AllDone_seq _ _ bern _ m _ (AllDone_and (hall m) (rt_lab_alldone hO bern m _ hQ.2.2.2.2.1)) ?_
  rintro c' ⟨⟨hR, hM, -⟩, hl⟩
  have hQ' := rt_QI_bern hQ hR hM hl
  have h915 : c'.N 915 = 0 := by rw [hR.1 915 (by decide) (by simp), v915]
  refine AllDone_ite _ _ _ _ m c' (fun _ => h3 (Cond.after (.njz 402) c') hQ' h915 m) (fun _ => ?_)
  obtain ⟨hw, -, -⟩ := rt_QI_qset (O := O) (y := Cond.after (.njz 402) c') hQ' 0 (by norm_num)
  exact AllDone_imp (AllDone_of_DExec (rt_dexec_insSeq (qSet 0) (rt_noflip (qSet 0) (by decide)) _) m)
    (fun y hy => by subst hy; exact hw)

theorem qbody_done {bern fac : Stmt} {C : ℕ → ℕ} (hB : BernOK bern C) {Δ lb : ℕ} {O : Oracle}
    (hO : OracleOK O Δ lb) {c1 : Config} (h47 : c1.N 904 ≤ c1.N 907) (h7 : 0 < c1.N 907)
    (h2 : ∀ z, QI Δ lb c1 z → z.N 915 = 0 → ∀ m, AllDone (QI Δ lb c1) (sem O noExt (qQ2 bern fac) m z))
    (y : Config) (hy : QI Δ lb c1 y) (hy15 : y.N 915 = 0) (m : ℕ) :
    AllDone (QI Δ lb c1) (sem O noExt (qBody bern fac) m y) := by
  have hQ := rt_QI_fold (O := O) hO [.ncopy 400 904, .ncopy 401 907] (by decide) (by decide)
    (by decide) (by decide) (by decide) hy
  have v400 : ([Instr.ncopy 400 904, .ncopy 401 907].foldl (exec O (fun _ => false) noExt) y).N 400
      = c1.N 904 := by
    simp [exec, Config.next, Config.charge, Function.update_apply,
      hy.1 904 (by decide) (by decide) (by decide)]
  have v401 : ([Instr.ncopy 400 904, .ncopy 401 907].foldl (exec O (fun _ => false) noExt) y).N 401
      = c1.N 907 := by
    simp [exec, Config.next, Config.charge, Function.update_apply,
      hy.1 907 (by decide) (by decide) (by decide)]
  have v915 : ([Instr.ncopy 400 904, .ncopy 401 907].foldl (exec O (fun _ => false) noExt) y).N 915
      = 0 := by
    simp [exec, Config.next, Config.charge, Function.update_apply, hy15]
  unfold qBody
  generalize hy2 : [Instr.ncopy 400 904, .ncopy 401 907].foldl (exec O (fun _ => false) noExt) y = y2
    at hQ v400 v401 v915
  refine AllDone_seq (fun c => c = y2) _ _ _ m y
    (by rw [← hy2]; exact AllDone_of_DExec (rt_dexec_insSeq [.ncopy 400 904, .ncopy 401 907]
      (rt_noflip [.ncopy 400 904, .ncopy 401 907] (by decide)) y) m) ?_
  intro c hc
  rw [hc]
  obtain ⟨hall, -, -⟩ := hB O y2 (by show y2.N 400 ≤ y2.N 401; rw [v400, v401]; exact h47)
    (by show 0 < y2.N 401; rw [v401]; exact h7)
  refine AllDone_seq _ _ bern _ m _ (AllDone_and (hall m) (rt_lab_alldone hO bern m _ hQ.2.2.2.2.1)) ?_
  rintro c' ⟨⟨hR, hM, -⟩, hl⟩
  have hQ' := rt_QI_bern hQ hR hM hl
  have h915 : c'.N 915 = 0 := by rw [hR.1 915 (by decide) (by simp), v915]
  refine AllDone_ite _ _ _ _ m c' (fun _ => h2 (Cond.after (.njz 402) c') hQ' h915 m) (fun _ => ?_)
  obtain ⟨hw, -, -⟩ := rt_QI_qset (O := O) (y := Cond.after (.njz 402) c') hQ' 1 (by norm_num)
  exact AllDone_imp (AllDone_of_DExec (rt_dexec_insSeq (qSet 1) (rt_noflip (qSet 1) (by decide)) _) m)
    (fun y hy => by subst hy; exact hw)

theorem rt_QI_exit {Δ lb : ℕ} {x c1 w : Config}
    (hfr : ∀ j, j / 100 ≠ 9 → c1.N j = x.N j ∧ c1.L j = x.L j ∧ c1.A j = x.A j)
    (hres : c1.result = x.result) (hmem : MemEq x c1) (h : QI Δ lb c1 w) :
    RegFrame bsQ [] x w ∧ MemBelow (fb Δ 1) x w := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := h
  have hsub : ∀ b ∈ bsFac, b ∈ bsQ := by decide
  have k9 : ∀ j, j / 100 ∉ bsQ → j / 100 ≠ 9 := fun j hj e => hj (by rw [e]; decide)
  have kF : ∀ j, j / 100 ∉ bsQ → j / 100 ∉ bsFac := fun j hj e => hj (hsub _ e)
  refine ⟨⟨fun j hj _ => ?_, fun j hj => ?_, h4.trans hres⟩, fun a ha => ?_⟩
  · have a1 : j ≠ 901 := by rintro rfl; exact hj (by decide)
    have a2 : j ≠ 915 := by rintro rfl; exact hj (by decide)
    rw [h1 j (kF j hj) a1 a2, (hfr j (k9 j hj)).1]
  · rw [(h2 j (kF j hj)).1, (h2 j (kF j hj)).2, (hfr j (k9 j hj)).2.1, (hfr j (k9 j hj)).2.2]
    exact ⟨rfl, rfl⟩
  · obtain ⟨m1, m2, m3⟩ := h3 a ha
    rw [m1, m2, m3, hmem.1, hmem.2.1, hmem.2.2]
    exact ⟨rfl, rfl, rfl⟩

theorem q_consts (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (v0 : I.vertices)
    (hs : Standing Δ lam) (hI : ValidInput I Δ) (hv0 : v0 ∉ ctxD I []) (i : ℕ)
    (hi : i < (rtOns I v0).length) :
    0 < EDv Δ lam * 2 ^ kP Δ lam ∧ 0 < EDv Δ lam * rtr Δ lam I v0 i ∧
    ENv Δ lam * scaleS (kP Δ lam) (rtr Δ lam I v0 i) ≤ EDv Δ lam * rtr Δ lam I v0 i := by
  have hch := rt_child Δ lam I v0 hs hI hv0 i hi
  have hcn := center_nums Δ lam hs (rtr Δ lam I v0 i) hch.2.2.2.1
  obtain ⟨-, hED0⟩ := etaND_pos Δ lam hs
  have hEDv : 0 < EDv Δ lam := hED0
  exact ⟨Nat.mul_pos hEDv (Nat.two_pow_pos _), Nat.mul_pos hEDv hcn.2.1, hcn.2.2.1⟩

theorem q_done (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (v0 : I.vertices) (lb : ℕ)
    (hs : Standing Δ lam) (hI : ValidInput I Δ) (hO : OracleOK I.oracle Δ lb)
    (hv0 : v0 ∉ ctxD I []) {bern fac : Stmt} {C : ℕ → ℕ} {Kf : ℕ} (hB : BernOK bern C)
    (hF : FacOK Δ lam fac Kf) (x : Config) (i : ℕ) (hH : QH Δ lam I v0 lb x i) (n : ℕ) :
    AllDone (fun y => RegFrame bsQ [] x y ∧ MemBelow (fb Δ 1) x y ∧ y.N 901 ≤ 1 ∧ LabOK lb y)
      (sem I.oracle noExt (qcoinCode bern fac) n x) := by
  obtain ⟨hC, -⟩ := q_setup' Δ lam I v0 lb hs hI hv0 x i hH
  have hi : i < (rtOns I v0).length := hH.2.2.2.2.1
  have hL1 := rt_lab_fold hO qSetup x hH.2.1
  obtain ⟨k1, k2, k3⟩ := q_consts Δ lam I v0 hs hI hv0 i hi
  unfold qcoinCode
  generalize hc1 : qSetup.foldl (exec I.oracle (fun _ => false) noExt) x = c1 at hC hL1
  obtain ⟨c902, c903, c900, c904, c907, c908, c909, c915, cfr, cres, cmem⟩ := id hC
  have h47 : c1.N 904 ≤ c1.N 907 := by rw [c904, c907]; omega
  have h7 : 0 < c1.N 907 := by rw [c907]; omega
  have h89 : c1.N 908 ≤ c1.N 909 := by rw [c908, c909]; omega
  have h9 : 0 < c1.N 909 := by rw [c909]; omega
  have hQ1 : QI Δ lb c1 c1 := ⟨fun j _ _ _ => rfl, fun j _ => ⟨rfl, rfl⟩, fun a _ => ⟨rfl, rfl, rfl⟩,
    rfl, hL1, Or.inl c915, by omega⟩
  refine AllDone_seq (fun c => c = c1) _ _ _ n x
    (by rw [← hc1]; exact AllDone_of_DExec (rt_dexec_insSeq qSetup (rt_noflip qSetup (by decide)) x) n)
    ?_
  intro c hc
  rw [hc]
  refine AllDone_loop (QI Δ lb c1) _ _ _ (fun y hy hc m => ?_) (fun y hy hc => ?_) n c1 hQ1
  · have hy15 : y.N 915 = 0 := by simpa [Cond.holds] using hc
    exact AllDone_imp (qbody_done hB hO h47 h7
      (q2_done hB hO h89 h9 (q3_done Δ lam I v0 lb hs hI hO hv0 hF x c1 i hH hC))
      (Cond.after (.njz 915) y) hy hy15 m) (fun w hw => hw)
  · have hy15 : y.N 915 ≠ 0 := by simpa [Cond.holds] using hc
    obtain ⟨hR, hM⟩ := rt_QI_exit cfr cres cmem (w := jmpC (Cond.after (.njz 915) y)) hy
    refine ⟨hR, hM, ?_, hy.2.2.2.2.1⟩
    rcases hy.2.2.2.2.2.1 with h | h
    · exact absurd h hy15
    · exact h

theorem rt_cb_mono {O : Oracle} {S : Stmt} {c : Config} {Kw Kb Kw' Kb' : ℕ}
    (h : CostBound O S c Kw Kb) (hw : Kw ≤ Kw') (hb : Kb ≤ Kb') : CostBound O S c Kw' Kb' := by
  intro n
  obtain ⟨h1, h2⟩ := h n
  exact ⟨h1.trans (Nat.cast_le.2 (by omega)), h2.trans (Nat.cast_le.2 (by omega))⟩

theorem rt_cb_skip {O : Oracle} (c : Config) : CostBound O .skip c 0 0 := by
  intro n
  simp [E_skip]

theorem rt_E_shift {O : Oracle} {ξ : ℕ → ℕ → Bool} (S : Stmt) (n : ℕ) (c : Config)
    (cst : Config → ℕ) (k : ℕ) :
    E O ξ S n (fun y => ((cst y + k : ℕ) : ENNReal)) (fun y => (cst y : ENNReal)) c ≤
      E O ξ S n (fun y => (cst y : ENNReal)) (fun y => (cst y : ENNReal)) c + k := by
  have h := E_add (O := O) (ξ := ξ) S n (fun y => (cst y : ENNReal)) (fun _ => (k : ENNReal))
    (fun y => (cst y : ENNReal)) (fun _ => 0) c
  simp only [add_zero] at h
  have e : (fun y => ((cst y + k : ℕ) : ENNReal)) = (fun y => (cst y : ENNReal) + (k : ENNReal)) := by
    funext y; push_cast; rfl
  rw [e, h]
  gcongr
  calc E O ξ S n (fun _ => (k : ENNReal)) (fun _ => 0) c ≤
        E O ξ S n (fun _ => (k : ENNReal)) (fun _ => (k : ENNReal)) c :=
        E_mono _ _ (fun _ => le_rfl) (fun _ => zero_le) c
    _ = k := E_const _ _ _ _

theorem rt_cb_ite {O : Oracle} (C : Cond) (s t : Stmt) (c : Config) (Kw Kb a b : ℕ)
    (hw : C.cw c ≤ a) (hb : C.cb c ≤ b)
    (h1 : C.holds c = true → CostBound O s (C.after c) Kw Kb)
    (h2 : C.holds c = false → CostBound O t (C.after c) Kw Kb) :
    CostBound O (.ite C s t) c (a + 1 + Kw) (b + 1 + Kb) := by
  intro n
  rw [E_ite, E_ite]
  have ew : (C.after c).word = c.word + C.cw c := rfl
  have eb : (C.after c).bit = c.bit + C.cb c := rfl
  by_cases hc : C.holds c = true
  · rw [if_pos hc, if_pos hc]
    obtain ⟨h1w, h1b⟩ := h1 hc n
    constructor
    · refine h1w.trans (Nat.cast_le.2 ?_); rw [ew]; omega
    · refine h1b.trans (Nat.cast_le.2 ?_); rw [eb]; omega
  · rw [if_neg hc, if_neg hc]
    have hc' : C.holds c = false := by simpa using hc
    obtain ⟨h2w, h2b⟩ := h2 hc' n
    constructor
    · calc _ ≤ E O noExt t n (fun y => (y.word : ENNReal)) (fun y => (y.word : ENNReal)) (C.after c) +
            ((1 : ℕ) : ENNReal) :=
            rt_E_shift (O := O) (ξ := noExt) t n (C.after c) (fun y => y.word) 1
        _ ≤ (((C.after c).word + Kw : ℕ) : ENNReal) + ((1 : ℕ) : ENNReal) := add_le_add h2w le_rfl
        _ = (((C.after c).word + Kw + 1 : ℕ) : ENNReal) := by push_cast; ring
        _ ≤ _ := Nat.cast_le.2 (by rw [ew]; omega)
    · calc _ ≤ E O noExt t n (fun y => (y.bit : ENNReal)) (fun y => (y.bit : ENNReal)) (C.after c) +
            ((1 : ℕ) : ENNReal) :=
            rt_E_shift (O := O) (ξ := noExt) t n (C.after c) (fun y => y.bit) 1
        _ ≤ (((C.after c).bit + Kb : ℕ) : ENNReal) + ((1 : ℕ) : ENNReal) := add_le_add h2b le_rfl
        _ = (((C.after c).bit + Kb + 1 : ℕ) : ENNReal) := by push_cast; ring
        _ ≤ _ := Nat.cast_le.2 (by rw [eb]; omega)

theorem rt_cb_ins {O : Oracle} (l : List Instr) (hl : ∀ i ∈ l, gl i = true) (c : Config)
    {Kw Kb : ℕ} (hd : DCost c (l.foldl (exec O (fun _ => false) noExt) c) Kw Kb) (t : Stmt)
    {Kt Kt' : ℕ} (ht : CostBound O t (l.foldl (exec O (fun _ => false) noExt) c) Kt Kt') :
    CostBound O (.seq (insSeq l) t) c (Kw + Kt) (Kb + Kt') :=
  CostBound_seq (P := fun x => x = l.foldl (exec O (fun _ => false) noExt) c) (insSeq l) t c
    Kw Kt Kb Kt'
    (fun n => AllDone_of_DExec (rt_dexec_insSeq l (rt_noflip l hl) c) n)
    (CostBound_of_DExec (rt_dexec_insSeq l (rt_noflip l hl) c) hd)
    (fun c' hc' => by rw [hc']; exact ht)

theorem rt_cb_insSeq {O : Oracle} (l : List Instr) (hl : ∀ i ∈ l, gl i = true) (c : Config)
    {Kw Kb : ℕ} (hd : DCost c (l.foldl (exec O (fun _ => false) noExt) c) Kw Kb) :
    CostBound O (insSeq l) c Kw Kb :=
  CostBound_of_DExec (rt_dexec_insSeq l (rt_noflip l hl) c) hd

theorem rt_sz1 {n : ℕ} (h : n ≤ 1) : sz n ≤ 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with rfl | rfl <;> simp [sz]

theorem q_bounds (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (v0 : I.vertices)
    (hs : Standing Δ lam) (hI : ValidInput I Δ) (hv0 : v0 ∉ ctxD I []) (x c1 : Config) (i : ℕ)
    (hi : i < (rtOns I v0).length) (hC : QC Δ lam I v0 i x c1) :
    c1.N 902 ≤ Vq Δ lam ∧ c1.N 903 ≤ Vq Δ lam ∧ c1.N 904 ≤ Vq Δ lam ∧ c1.N 907 ≤ Vq Δ lam ∧
    c1.N 908 ≤ Vq Δ lam ∧ c1.N 909 ≤ Vq Δ lam ∧ 1 ≤ Vq Δ lam ∧
    c1.N 907 ≤ c1.N 904 * (1 + 2 * lam.num.toNat) := by
  obtain ⟨c902, c903, c900, c904, c907, c908, c909, -, -, -, -⟩ := hC
  obtain ⟨-, -, k3⟩ := q_consts Δ lam I v0 hs hI hv0 i hi
  have hrM := rt_r_le Δ lam I v0 hs hI hv0 i hi
  have hSs := (mc_scale_facts (kP Δ lam) (rtr Δ lam I v0 i)).2.1
  have hWd : Wq Δ lam = EDv Δ lam + ENv Δ lam + 2 ^ kP Δ lam + 3 * maxR Δ lam + 3 * Δ + 10 := rfl
  have hVd : Vq Δ lam = 3 * (Wq Δ lam * Wq Δ lam) := rfl
  have hWW : Wq Δ lam ≤ Wq Δ lam * Wq Δ lam := Nat.le_mul_self _
  have p1 : EDv Δ lam * 2 ^ kP Δ lam ≤ Wq Δ lam * Wq Δ lam := Nat.mul_le_mul (by omega) (by omega)
  have p2 : EDv Δ lam * rtr Δ lam I v0 i ≤ Wq Δ lam * Wq Δ lam :=
    Nat.mul_le_mul (by omega) (by omega)
  have p3 : ENv Δ lam * scaleS (kP Δ lam) (rtr Δ lam I v0 i) ≤ Wq Δ lam * Wq Δ lam :=
    Nat.mul_le_mul (by omega) (by omega)
  have hp : EDv Δ lam * rtr Δ lam I v0 i ≤ EDv Δ lam * (lam.num.toNat * 2 ^ kP Δ lam) :=
    Nat.mul_le_mul_left _ hrM
  have e : EDv Δ lam * 2 ^ kP Δ lam * (1 + 2 * lam.num.toNat) =
      EDv Δ lam * 2 ^ kP Δ lam + 2 * (EDv Δ lam * (lam.num.toNat * 2 ^ kP Δ lam)) := by ring
  rw [c902, c903, c904, c907, c908, c909, e]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem q3_cost (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (v0 : I.vertices) (lb : ℕ)
    (hs : Standing Δ lam) (hI : ValidInput I Δ) (hO : OracleOK I.oracle Δ lb)
    (hv0 : v0 ∉ ctxD I []) {fac : Stmt} {Kf : ℕ} (hF : FacOK Δ lam fac Kf)
    (x c1 : Config) (i : ℕ) (hH : QH Δ lam I v0 lb x i) (hC : QC Δ lam I v0 i x c1)
    (z : Config) (hz : QI Δ lb c1 z) :
    CostBound I.oracle (qQ3 fac) z
      (4 * Ch (Vq Δ lam) + (Kf * 4 + (2 + 1 + 2 * Ch (Vq Δ lam))))
      (4 * (Ch (Vq Δ lam) + lb) + (Kf * (lb + 1) * 4 + (2 + 1 + 2 * (Ch (Vq Δ lam) + lb)))) := by
  have hi : i < (rtOns I v0).length := hH.2.2.2.2.1
  obtain ⟨b902, b903, -, -, -, -, b1, -⟩ := q_bounds Δ lam I v0 hs hI hv0 x c1 i hi hC
  obtain ⟨hQ4, -, hall, hcost⟩ := q_fac_call Δ lam I v0 lb hs hI hO hv0 hF x c1 i hH hC z hz
  have z902 : z.N 902 ≤ Vq Δ lam := by rw [hz.1 902 (by decide) (by decide) (by decide)]; exact b902
  have z903 : z.N 903 ≤ Vq Δ lam := by rw [hz.1 903 (by decide) (by decide) (by decide)]; exact b903
  have zl : Nat.size (z.L 900) ≤ lb := hz.2.2.2.2.1.1 900
  have hd : DCost z (qFacIn.foldl (exec I.oracle (fun _ => false) noExt) z) (4 * Ch (Vq Δ lam))
      (4 * (Ch (Vq Δ lam) + lb)) := by
    refine rt_fold_cost' (Vq Δ lam) lb I.oracle qFacIn z ?_
    simp [OpsAll, qFacIn, OpsLe, exec, Config.next, Config.charge, Function.update_apply, z902, z903,
      zl, b1]
  unfold qQ3
  refine rt_cb_ins qFacIn (by decide) z hd _ ?_
  refine CostBound_seq _ _ _ (Kf * 4) _ (Kf * (lb + 1) * 4) _ hall hcost (fun c' hc' => ?_)
  obtain ⟨⟨hR, hM, h803⟩, hl⟩ := hc'
  have hQ' := rt_QI_fac hQ4 hR hM hl
  have hs1 := rt_sz1 h803
  refine rt_cb_ite (.njz 803) .skip (insSeq (qSet 0)) c' (2 * Ch (Vq Δ lam))
    (2 * (Ch (Vq Δ lam) + lb)) 2 2 (by show 1 + sz (c'.N 803) ≤ 2; omega)
    (by show 1 + sz (c'.N 803) ≤ 2; omega)
    (fun _ => rt_cb_mono (rt_cb_skip _) (Nat.zero_le _) (Nat.zero_le _)) (fun _ => ?_)
  refine rt_cb_insSeq (qSet 0) (by decide) _ (rt_fold_cost' (Vq Δ lam) lb I.oracle (qSet 0) _ ?_)
  simp [OpsAll, qSet, OpsLe, b1]

theorem q2_cost {bern fac : Stmt} {C : ℕ → ℕ} (hB : BernOK bern C) (hCm : Monotone C)
    {Δ lb : ℕ} {O : Oracle} (V : ℕ) (hO : OracleOK O Δ lb) {c1 : Config}
    (h89 : c1.N 908 ≤ c1.N 909) (h9 : 0 < c1.N 909) (b908 : c1.N 908 ≤ V) (b909 : c1.N 909 ≤ V)
    (b1 : 1 ≤ V) (K3w K3b : ℕ) (hK3 : 2 * Ch V ≤ K3w ∧ 2 * (Ch V + lb) ≤ K3b)
    (h3 : ∀ z, QI Δ lb c1 z → z.N 915 = 0 → CostBound O (qQ3 fac) z K3w K3b)
    (z : Config) (hz : QI Δ lb c1 z) (hz15 : z.N 915 = 0) :
    CostBound O (qQ2 bern fac) z (2 * Ch V + (C V + (2 + 1 + K3w)))
      (2 * (Ch V + lb) + (C V + (2 + 1 + K3b))) := by
  have hQ := rt_QI_fold (O := O) hO [.ncopy 400 908, .ncopy 401 909] (by decide) (by decide)
    (by decide) (by decide) (by decide) hz
  have z908 := hz.1 908 (by decide) (by decide) (by decide)
  have z909 := hz.1 909 (by decide) (by decide) (by decide)
  have v400 : ([Instr.ncopy 400 908, .ncopy 401 909].foldl (exec O (fun _ => false) noExt) z).N 400
      = c1.N 908 := by
    simp [exec, Config.next, Config.charge, Function.update_apply, z908]
  have v401 : ([Instr.ncopy 400 908, .ncopy 401 909].foldl (exec O (fun _ => false) noExt) z).N 401
      = c1.N 909 := by
    simp [exec, Config.next, Config.charge, Function.update_apply, z909]
  have v915 : ([Instr.ncopy 400 908, .ncopy 401 909].foldl (exec O (fun _ => false) noExt) z).N 915
      = 0 := by
    simp [exec, Config.next, Config.charge, Function.update_apply, hz15]
  have hd : DCost z ([Instr.ncopy 400 908, .ncopy 401 909].foldl (exec O (fun _ => false) noExt) z)
      (2 * Ch V) (2 * (Ch V + lb)) := by
    refine rt_fold_cost' V lb O [.ncopy 400 908, .ncopy 401 909] z ?_
    simp [OpsAll, OpsLe, exec, Config.next, Config.charge, Function.update_apply, z908, z909, b908,
      b909]
  unfold qQ2
  refine rt_cb_ins [.ncopy 400 908, .ncopy 401 909] (by decide) z hd _ ?_
  generalize [Instr.ncopy 400 908, .ncopy 401 909].foldl (exec O (fun _ => false) noExt) z = y3
    at hQ v400 v401 v915
  obtain ⟨hall, -, hcost⟩ := hB O y3 (by show y3.N 400 ≤ y3.N 401; rw [v400, v401]; exact h89)
    (by show 0 < y3.N 401; rw [v401]; exact h9)
  have hCV : C (y3.N (blk bBern 1)) ≤ C V := hCm (by show y3.N 401 ≤ V; rw [v401]; exact b909)
  refine CostBound_seq _ _ _ (C V) _ (C V) _ (fun n => AllDone_and (hall n)
    (rt_lab_alldone hO bern n _ hQ.2.2.2.2.1)) (rt_cb_mono hcost hCV hCV) (fun c' hc' => ?_)
  obtain ⟨⟨hR, hM, h402⟩, hl⟩ := hc'
  have hQ' := rt_QI_bern hQ hR hM hl
  have h915 : c'.N 915 = 0 := by rw [hR.1 915 (by decide) (by simp), v915]
  have hs1 : sz (c'.N 402) ≤ 1 := rt_sz1 h402
  refine rt_cb_ite (.njz 402) _ _ c' K3w K3b 2 2 (by show 1 + sz (c'.N 402) ≤ 2; omega)
    (by show 1 + sz (c'.N 402) ≤ 2; omega)
    (fun _ => h3 (Cond.after (.njz 402) c') hQ' h915) (fun _ => ?_)
  refine rt_cb_mono (rt_cb_insSeq (qSet 0) (by decide) _
    (rt_fold_cost' V lb O (qSet 0) _ (by simp [OpsAll, qSet, OpsLe, b1]))) hK3.1 hK3.2

theorem qbody_cost {bern fac : Stmt} {C : ℕ → ℕ} (hB : BernOK bern C) (hCm : Monotone C)
    {Δ lb : ℕ} {O : Oracle} (V : ℕ) (hO : OracleOK O Δ lb) {c1 : Config}
    (h47 : c1.N 904 ≤ c1.N 907) (h7 : 0 < c1.N 907) (b904 : c1.N 904 ≤ V) (b907 : c1.N 907 ≤ V)
    (b1 : 1 ≤ V) (K2w K2b : ℕ) (hK2 : 2 * Ch V ≤ K2w ∧ 2 * (Ch V + lb) ≤ K2b)
    (h2 : ∀ z, QI Δ lb c1 z → z.N 915 = 0 → CostBound O (qQ2 bern fac) z K2w K2b)
    (y : Config) (hy : QI Δ lb c1 y) (hy15 : y.N 915 = 0) :
    CostBound O (qBody bern fac) y (2 * Ch V + (C V + (2 + 1 + K2w)))
      (2 * (Ch V + lb) + (C V + (2 + 1 + K2b))) := by
  have hQ := rt_QI_fold (O := O) hO [.ncopy 400 904, .ncopy 401 907] (by decide) (by decide)
    (by decide) (by decide) (by decide) hy
  have y904 := hy.1 904 (by decide) (by decide) (by decide)
  have y907 := hy.1 907 (by decide) (by decide) (by decide)
  have v400 : ([Instr.ncopy 400 904, .ncopy 401 907].foldl (exec O (fun _ => false) noExt) y).N 400
      = c1.N 904 := by
    simp [exec, Config.next, Config.charge, Function.update_apply, y904]
  have v401 : ([Instr.ncopy 400 904, .ncopy 401 907].foldl (exec O (fun _ => false) noExt) y).N 401
      = c1.N 907 := by
    simp [exec, Config.next, Config.charge, Function.update_apply, y907]
  have v915 : ([Instr.ncopy 400 904, .ncopy 401 907].foldl (exec O (fun _ => false) noExt) y).N 915
      = 0 := by
    simp [exec, Config.next, Config.charge, Function.update_apply, hy15]
  have hd : DCost y ([Instr.ncopy 400 904, .ncopy 401 907].foldl (exec O (fun _ => false) noExt) y)
      (2 * Ch V) (2 * (Ch V + lb)) := by
    refine rt_fold_cost' V lb O [.ncopy 400 904, .ncopy 401 907] y ?_
    simp [OpsAll, OpsLe, exec, Config.next, Config.charge, Function.update_apply, y904, y907, b904,
      b907]
  unfold qBody
  refine rt_cb_ins [.ncopy 400 904, .ncopy 401 907] (by decide) y hd _ ?_
  generalize [Instr.ncopy 400 904, .ncopy 401 907].foldl (exec O (fun _ => false) noExt) y = y2
    at hQ v400 v401 v915
  obtain ⟨hall, -, hcost⟩ := hB O y2 (by show y2.N 400 ≤ y2.N 401; rw [v400, v401]; exact h47)
    (by show 0 < y2.N 401; rw [v401]; exact h7)
  have hCV : C (y2.N (blk bBern 1)) ≤ C V := hCm (by show y2.N 401 ≤ V; rw [v401]; exact b907)
  refine CostBound_seq _ _ _ (C V) _ (C V) _ (fun n => AllDone_and (hall n)
    (rt_lab_alldone hO bern n _ hQ.2.2.2.2.1)) (rt_cb_mono hcost hCV hCV) (fun c' hc' => ?_)
  obtain ⟨⟨hR, hM, h402⟩, hl⟩ := hc'
  have hQ' := rt_QI_bern hQ hR hM hl
  have h915 : c'.N 915 = 0 := by rw [hR.1 915 (by decide) (by simp), v915]
  have hs1 : sz (c'.N 402) ≤ 1 := rt_sz1 h402
  refine rt_cb_ite (.njz 402) _ _ c' K2w K2b 2 2 (by show 1 + sz (c'.N 402) ≤ 2; omega)
    (by show 1 + sz (c'.N 402) ≤ 2; omega)
    (fun _ => h2 (Cond.after (.njz 402) c') hQ' h915) (fun _ => ?_)
  refine rt_cb_mono (rt_cb_insSeq (qSet 1) (by decide) _
    (rt_fold_cost' V lb O (qSet 1) _ (by simp [OpsAll, qSet, OpsLe, b1]))) hK2.1 hK2.2

theorem q_prob {bern fac : Stmt} {C : ℕ → ℕ} (hB : BernOK bern C) {Δ lb : ℕ} {O : Oracle}
    (hO : OracleOK O Δ lb) {c1 : Config} (h47 : c1.N 904 ≤ c1.N 907) (h7 : 0 < c1.N 907) (M : ℕ)
    (y : Config) (hy : QI Δ lb c1 y) (hy15 : y.N 915 = 0) :
    Ep O noExt (qBody bern fac) (fun c => ((if c.N 915 = 0 then M else 0 : ℕ) : ENNReal)) y ≤
      ((c1.N 907 - c1.N 904 : ℕ) : ENNReal) / (c1.N 907 : ENNReal) * (M : ENNReal) := by
  have h := qbody_law (fac := fac) hB hO h47 h7
    (fun c => ((if c.N 915 = 0 then M else 0 : ℕ) : ENNReal)) 0 (M : ENNReal)
    (fun w _ h15 _ => by
      show ((if w.N 915 = 0 then M else 0 : ℕ) : ENNReal) ≤ 0
      rw [if_neg (by omega)]; simp)
    (fun z _ _ => (Ep_mono (O := O) (ξ := noExt) (qQ2 bern fac) (f' := fun _ => (M : ENNReal))
      (fun c => by split_ifs <;> simp) z).trans (rt_Ep_const_le _ _ _)) y hy hy15
  simpa using h

theorem rt_ratio (A Q a T : ℕ) (hQ : Q ≤ A * (1 + 2 * a)) :
    ((Q - A : ℕ) : ENNReal) / (Q : ENNReal) * ((T * (1 + 2 * a) : ℕ) : ENNReal) + (T : ENNReal) ≤
      ((T * (1 + 2 * a) : ℕ) : ENNReal) := by
  have key : (Q - A) * (T * (1 + 2 * a)) ≤ (2 * a * T) * Q := by
    have hX : Q - A ≤ 2 * a * A := by
      have : A * (1 + 2 * a) = A + 2 * a * A := by ring
      omega
    rcases Nat.le_total A Q with hAQ | hAQ
    · obtain ⟨X, rfl⟩ : ∃ X, Q = A + X := ⟨Q - A, by omega⟩
      rw [Nat.add_sub_cancel_left] at hX ⊢
      nlinarith [Nat.mul_le_mul_left T hX]
    · rw [Nat.sub_eq_zero_of_le hAQ]; simp
  have h1 : ((Q - A : ℕ) : ENNReal) / (Q : ENNReal) * ((T * (1 + 2 * a) : ℕ) : ENNReal) ≤
      ((2 * a * T : ℕ) : ENNReal) := by
    rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv]
    apply ENNReal.div_le_of_le_mul
    rw [← Nat.cast_mul, ← Nat.cast_mul]
    exact_mod_cast key
  calc _ ≤ ((2 * a * T : ℕ) : ENNReal) + (T : ENNReal) := add_le_add h1 le_rfl
    _ = ((T * (1 + 2 * a) : ℕ) : ENNReal) := by push_cast; ring

theorem q_loop_cost {bern fac : Stmt} {O : Oracle} {Δ lb : ℕ} {c1 : Config} (cst : Config → ℕ)
    (hjmp : ∀ y, cst (jmpC y) = cst y + 1)
    (haft : ∀ y, y.N 915 ≤ 1 → cst (Cond.after (.njz 915) y) ≤ cst y + 2)
    (K M : ℕ)
    (hdone : ∀ y, QI Δ lb c1 y → y.N 915 = 0 → ∀ m,
      AllDone (QI Δ lb c1) (sem O noExt (qBody bern fac) m y))
    (hcost : ∀ y, QI Δ lb c1 y → y.N 915 = 0 → ∀ m,
      E O noExt (qBody bern fac) m (fun x => (cst x : ENNReal)) (fun x => (cst x : ENNReal)) y ≤
        ((cst y + K : ℕ) : ENNReal))
    (hprob : ∀ y, QI Δ lb c1 y → y.N 915 = 0 →
      Ep O noExt (qBody bern fac) (fun c => ((if c.N 915 = 0 then M else 0 : ℕ) : ENNReal)) y ≤
        ((c1.N 907 - c1.N 904 : ℕ) : ENNReal) / (c1.N 907 : ENNReal) * (M : ENNReal))
    (hratio : ((c1.N 907 - c1.N 904 : ℕ) : ENNReal) / (c1.N 907 : ENNReal) * (M : ENNReal) +
      ((K + 6 : ℕ) : ENNReal) ≤ (M : ENNReal))
    (h0 : QI Δ lb c1 c1) (h015 : c1.N 915 = 0) (n : ℕ) :
    E O noExt (.loop (.njz 915) (qBody bern fac)) n (fun x => (cst x : ENNReal))
      (fun x => (cst x : ENNReal)) c1 ≤ ((cst c1 + M : ℕ) : ENNReal) := by
  classical
  let X : Config → ENNReal := fun y =>
    if QI Δ lb c1 y then ((cst y + (if y.N 915 = 0 then M else 3) : ℕ) : ENNReal) else ⊤
  have hg : ∀ y, (cst y : ENNReal) ≤ X y := by
    intro y
    by_cases hQ : QI Δ lb c1 y
    · simp only [X, if_pos hQ]; exact Nat.cast_le.2 (Nat.le_add_right _ _)
    · simp only [X, if_neg hQ]; exact le_top
  have hexit : ∀ y, (Cond.njz 915).holds y = false →
      (cst (jmpC (Cond.after (.njz 915) y)) : ENNReal) ≤ X y := by
    intro y hy
    have hy15 : y.N 915 ≠ 0 := by simpa [Cond.holds] using hy
    by_cases hQ : QI Δ lb c1 y
    · simp only [X, if_pos hQ, if_neg hy15]
      have h1 := haft y hQ.2.2.2.2.2.2
      rw [hjmp]
      exact Nat.cast_le.2 (by omega)
    · simp only [X, if_neg hQ]; exact le_top
  have hbody : ∀ y, (Cond.njz 915).holds y = true → ∀ m,
      E O noExt (qBody bern fac) m (fun c' => X (jmpC c')) (fun x => (cst x : ENNReal))
        (Cond.after (.njz 915) y) ≤ X y := by
    intro y hy m
    have hy15 : y.N 915 = 0 := by simpa [Cond.holds] using hy
    by_cases hQ : QI Δ lb c1 y
    · have hXy : X y = ((cst y + M : ℕ) : ENNReal) := by simp only [X, if_pos hQ, if_pos hy15]
      rw [hXy]
      have ha := haft y (by omega)
      calc E O noExt (qBody bern fac) m (fun c' => X (jmpC c')) (fun x => (cst x : ENNReal))
            (Cond.after (.njz 915) y)
          ≤ E O noExt (qBody bern fac) m (fun c' => (cst c' : ENNReal) + (((4 : ℕ) : ENNReal) +
              ((if c'.N 915 = 0 then M else 0 : ℕ) : ENNReal))) (fun x => (cst x : ENNReal))
              (Cond.after (.njz 915) y) := by
            refine E_mono_all _ _ _ (hdone (Cond.after (.njz 915) y) hQ hy15 m) (fun c' hc' => ?_)
              (fun _ => le_rfl)
            have e15 : (jmpC c').N 915 = c'.N 915 := rfl
            simp only [X, if_pos (show QI Δ lb c1 (jmpC c') from hc'), hjmp, e15]
            rw [← Nat.cast_add, ← Nat.cast_add]
            exact Nat.cast_le.2 (by split_ifs <;> omega)
        _ ≤ E O noExt (qBody bern fac) m (fun x => (cst x : ENNReal)) (fun x => (cst x : ENNReal))
              (Cond.after (.njz 915) y) + ((4 : ℕ) : ENNReal) +
            Ep O noExt (qBody bern fac) (fun c => ((if c.N 915 = 0 then M else 0 : ℕ) : ENNReal))
              (Cond.after (.njz 915) y) := rt_E_split _ _ _ cst _ _
        _ ≤ ((cst (Cond.after (.njz 915) y) + K : ℕ) : ENNReal) + ((4 : ℕ) : ENNReal) +
            ((c1.N 907 - c1.N 904 : ℕ) : ENNReal) / (c1.N 907 : ENNReal) * (M : ENNReal) := by
            gcongr
            · exact hcost (Cond.after (.njz 915) y) hQ hy15 m
            · exact hprob (Cond.after (.njz 915) y) hQ hy15
        _ ≤ (cst y : ENNReal) + (((c1.N 907 - c1.N 904 : ℕ) : ENNReal) / (c1.N 907 : ENNReal) *
              (M : ENNReal) + ((K + 6 : ℕ) : ENNReal)) := by
            have : ((cst (Cond.after (.njz 915) y) + K : ℕ) : ENNReal) + ((4 : ℕ) : ENNReal) ≤
                (cst y : ENNReal) + ((K + 6 : ℕ) : ENNReal) := by
              rw [← Nat.cast_add, ← Nat.cast_add]; exact Nat.cast_le.2 (by omega)
            calc _ ≤ (cst y : ENNReal) + ((K + 6 : ℕ) : ENNReal) +
                  ((c1.N 907 - c1.N 904 : ℕ) : ENNReal) / (c1.N 907 : ENNReal) * (M : ENNReal) :=
                  add_le_add this le_rfl
              _ = _ := by ring
        _ ≤ (cst y : ENNReal) + (M : ENNReal) := add_le_add le_rfl hratio
        _ = ((cst y + M : ℕ) : ENNReal) := by push_cast; ring
    · have hXy : X y = ⊤ := by simp only [X, if_neg hQ]
      rw [hXy]; exact le_top
  calc _ ≤ X c1 := E_loop_park (O := O) (ξ := noExt) (.njz 915) (qBody bern fac)
        (fun x => (cst x : ENNReal)) (fun x => (cst x : ENNReal)) X hg hbody hexit n c1
    _ = _ := by simp only [X, if_pos h0, if_pos h015, add_zero]

def qK3w (Δ : ℕ) (lam : ℚ) (Kf : ℕ) : ℕ :=
  4 * Ch (Vq Δ lam) + (Kf * 4 + (2 + 1 + 2 * Ch (Vq Δ lam)))
def qK3b (Δ : ℕ) (lam : ℚ) (Kf lb : ℕ) : ℕ :=
  4 * (Ch (Vq Δ lam) + lb) + (Kf * (lb + 1) * 4 + (2 + 1 + 2 * (Ch (Vq Δ lam) + lb)))
def qK2w (Δ : ℕ) (lam : ℚ) (C : ℕ → ℕ) (Kf : ℕ) : ℕ :=
  2 * Ch (Vq Δ lam) + (C (Vq Δ lam) + (2 + 1 + qK3w Δ lam Kf))
def qK2b (Δ : ℕ) (lam : ℚ) (C : ℕ → ℕ) (Kf lb : ℕ) : ℕ :=
  2 * (Ch (Vq Δ lam) + lb) + (C (Vq Δ lam) + (2 + 1 + qK3b Δ lam Kf lb))
def qKbw (Δ : ℕ) (lam : ℚ) (C : ℕ → ℕ) (Kf : ℕ) : ℕ :=
  2 * Ch (Vq Δ lam) + (C (Vq Δ lam) + (2 + 1 + qK2w Δ lam C Kf))
def qKbb (Δ : ℕ) (lam : ℚ) (C : ℕ → ℕ) (Kf lb : ℕ) : ℕ :=
  2 * (Ch (Vq Δ lam) + lb) + (C (Vq Δ lam) + (2 + 1 + qK2b Δ lam C Kf lb))
def qMw (Δ : ℕ) (lam : ℚ) (C : ℕ → ℕ) (Kf : ℕ) : ℕ :=
  (qKbw Δ lam C Kf + 6) * (1 + 2 * lam.num.toNat)
def qMb (Δ : ℕ) (lam : ℚ) (C : ℕ → ℕ) (Kf lb : ℕ) : ℕ :=
  (qKbb Δ lam C Kf lb + 6) * (1 + 2 * lam.num.toNat)

def qCw (Δ : ℕ) (lam : ℚ) (C : ℕ → ℕ) (Kf : ℕ) : ℕ := 19 * Ch (Vq Δ lam) + qMw Δ lam C Kf

def qCb (Δ : ℕ) (lam : ℚ) (C : ℕ → ℕ) (Kf lb : ℕ) : ℕ :=
  19 * (Ch (Vq Δ lam) + lb) + qMb Δ lam C Kf lb

theorem q_cost (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (v0 : I.vertices) (lb : ℕ)
    (hs : Standing Δ lam) (hI : ValidInput I Δ) (hO : OracleOK I.oracle Δ lb)
    (hv0 : v0 ∉ ctxD I []) {bern fac : Stmt} {C : ℕ → ℕ} {Kf : ℕ} (hB : BernOK bern C)
    (hCm : Monotone C) (hF : FacOK Δ lam fac Kf) (x : Config) (i : ℕ)
    (hH : QH Δ lam I v0 lb x i) :
    CostBound I.oracle (qcoinCode bern fac) x (qCw Δ lam C Kf) (qCb Δ lam C Kf lb) := by
  obtain ⟨hC, hD⟩ := q_setup' Δ lam I v0 lb hs hI hv0 x i hH
  have hi : i < (rtOns I v0).length := hH.2.2.2.2.1
  have hL1 := rt_lab_fold hO qSetup x hH.2.1
  obtain ⟨k1, k2, k3⟩ := q_consts Δ lam I v0 hs hI hv0 i hi
  unfold qcoinCode qCw qCb
  refine rt_cb_ins qSetup (by decide) x hD _ ?_
  generalize qSetup.foldl (exec I.oracle (fun _ => false) noExt) x = c1 at hC hL1
  obtain ⟨c902, c903, c900, c904, c907, c908, c909, c915, cfr, cres, cmem⟩ := id hC
  obtain ⟨b902, b903, b904, b907, b908, b909, b1, bratio⟩ :=
    q_bounds Δ lam I v0 hs hI hv0 x c1 i hi hC
  have h47 : c1.N 904 ≤ c1.N 907 := by rw [c904, c907]; omega
  have h7 : 0 < c1.N 907 := by rw [c907]; omega
  have h89 : c1.N 908 ≤ c1.N 909 := by rw [c908, c909]; omega
  have h9 : 0 < c1.N 909 := by rw [c909]; omega
  have hQ1 : QI Δ lb c1 c1 := ⟨fun j _ _ _ => rfl, fun j _ => ⟨rfl, rfl⟩, fun a _ => ⟨rfl, rfl, rfl⟩,
    rfl, hL1, Or.inl c915, by omega⟩
  have h3 : ∀ z, QI Δ lb c1 z → z.N 915 = 0 →
      CostBound I.oracle (qQ3 fac) z (qK3w Δ lam Kf) (qK3b Δ lam Kf lb) :=
    fun z hz _ => q3_cost Δ lam I v0 lb hs hI hO hv0 hF x c1 i hH hC z hz
  have h2 : ∀ z, QI Δ lb c1 z → z.N 915 = 0 →
      CostBound I.oracle (qQ2 bern fac) z (qK2w Δ lam C Kf) (qK2b Δ lam C Kf lb) :=
    fun z hz hz15 => q2_cost hB hCm (Vq Δ lam) hO h89 h9 b908 b909 b1 _ _
      ⟨by unfold qK3w; omega, by unfold qK3b; omega⟩ h3 z hz hz15
  have hb : ∀ y, QI Δ lb c1 y → y.N 915 = 0 →
      CostBound I.oracle (qBody bern fac) y (qKbw Δ lam C Kf) (qKbb Δ lam C Kf lb) :=
    fun y hy hy15 => qbody_cost hB hCm (Vq Δ lam) hO h47 h7 b904 b907 b1 _ _
      ⟨by unfold qK2w; omega, by unfold qK2b; omega⟩ h2 y hy hy15
  have hdone : ∀ y, QI Δ lb c1 y → y.N 915 = 0 → ∀ m,
      AllDone (QI Δ lb c1) (sem I.oracle noExt (qBody bern fac) m y) :=
    fun y hy hy15 m => qbody_done hB hO h47 h7
      (q2_done hB hO h89 h9 (q3_done Δ lam I v0 lb hs hI hO hv0 hF x c1 i hH hC)) y hy hy15 m
  intro n
  constructor
  · exact q_loop_cost (fun y => y.word) (fun y => rfl)
      (fun y hy => by
        have := rt_sz1 hy
        show y.word + (1 + sz (y.N 915)) ≤ y.word + 2; omega)
      (qKbw Δ lam C Kf) (qMw Δ lam C Kf) hdone (fun y hy hy15 m => (hb y hy hy15 m).1)
      (fun y hy hy15 => q_prob hB hO h47 h7 _ y hy hy15)
      (rt_ratio (c1.N 904) (c1.N 907) lam.num.toNat (qKbw Δ lam C Kf + 6) bratio) hQ1 c915 n
  · exact q_loop_cost (fun y => y.bit) (fun y => rfl)
      (fun y hy => by
        have := rt_sz1 hy
        show y.bit + (1 + sz (y.N 915)) ≤ y.bit + 2; omega)
      (qKbb Δ lam C Kf lb) (qMb Δ lam C Kf lb) hdone (fun y hy hy15 m => (hb y hy hy15 m).2)
      (fun y hy hy15 => q_prob hB hO h47 h7 _ y hy hy15)
      (rt_ratio (c1.N 904) (c1.N 907) lam.num.toNat (qKbb Δ lam C Kf lb + 6) bratio) hQ1 c915 n

def Vr (Δ : ℕ) (lam : ℚ) : ℕ := Δ + lam.num.toNat + lam.den + 10

noncomputable def Qt (lam : ℚ) (I : LocalInstance) (v0 : I.vertices) (j : ℕ) : ℝ :=
  ∏ t ∈ Finset.Ico j (rtOns I v0).length, (1 + rtR lam I v0 t)⁻¹

noncomputable def RI (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (v0 : I.vertices) (lb : ℕ)
    (c y : Config) : Prop :=
  (∀ j, j / 100 ∉ bsRoot → y.N j = c.N j) ∧
  (∀ j, j / 100 ∉ bsRoot → y.L j = c.L j ∧ y.A j = c.A j) ∧
  y.result = c.result ∧ LabOK lb y ∧ RF Δ lam I v0 y ∧ y.N 1004 = (rtOns I v0).length ∧
  y.N 1005 ≤ 1 ∧ (y.N 1005 = 0 ∨ y.N 1001 ≤ 1)

noncomputable def RJ (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (v0 : I.vertices) (lb : ℕ)
    (c y : Config) : Prop :=
  RI Δ lam I v0 lb c y ∧ y.N 1005 = 0 ∧ y.N 1006 ≤ (rtOns I v0).length + 1

theorem rt_RF_mem {Δ : ℕ} {lam : ℚ} {I : LocalInstance} {v0 : I.vertices} (hI : ValidInput I Δ)
    {x y : Config} (h : RF Δ lam I v0 x)
    (hm : ∀ a, a < fb Δ 1 → y.Lm a = x.Lm a ∧ (a ≠ 1 → y.Nm a = x.Nm a)) : RF Δ lam I v0 y := by
  have hlen := rt_d_le Δ I v0 hI
  have hfb : fb Δ 1 = 4 * Δ + 8 := by simp [fb, fsz]
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨(hm 0 (by omega)).1.trans h1, ((hm 0 (by omega)).2 (by omega)).trans h2, fun i hi => ?_⟩
  obtain ⟨a1, a2, a3⟩ := h3 i hi
  exact ⟨(hm _ (by omega)).1.trans a1, ((hm _ (by omega)).2 (by omega)).trans a2,
    ((hm _ (by omega)).2 (by omega)).trans a3⟩

theorem rt_RI_params {Δ : ℕ} {lam : ℚ} {I : LocalInstance} {v0 : I.vertices} {lb : ℕ}
    {c y : Config} (hP : ParamsOK Δ lam c) (h : RI Δ lam I v0 lb c y) : ParamsOK Δ lam y :=
  rt_params_of hP (fun j hj => h.1 j (by
    have : j / 100 = 0 := Nat.div_eq_of_lt (by omega)
    rw [this]; decide))

theorem rt_RI_f {Δ : ℕ} {lam : ℚ} {I : LocalInstance} {v0 : I.vertices} {lb : ℕ}
    {f : Config → ENNReal} (hf : Insens bsRoot [1001] 0 f) {c w : Config}
    (h : RI Δ lam I v0 lb c w) {b : ℕ} (hb : w.N 1001 = b) : f w = f (setN c 1001 b) :=
  rt_insens_app hf h.1 h.2.1 (fun a ha => absurd ha (Nat.not_lt_zero a)) hb

theorem rt_RI_fold {Δ : ℕ} {lam : ℚ} {I : LocalInstance} {v0 : I.vertices} {lb : ℕ}
    (hO : OracleOK I.oracle Δ lb) (l : List Instr) (hg : ∀ i ∈ l, gl i = true)
    (hN : ∀ i ∈ l, ∀ r ∈ wN i, r / 100 ∈ bsRoot ∧ r ≠ 1001 ∧ r ≠ 1004 ∧ r ≠ 1005)
    (hL : ∀ i ∈ l, ∀ r ∈ wL i, r / 100 ∈ bsRoot) (hA : ∀ i ∈ l, ∀ r ∈ wA i, r / 100 ∈ bsRoot)
    (hM : ∀ i ∈ l, wM i = false) {c y : Config} (h : RI Δ lam I v0 lb c y) :
    RI Δ lam I v0 lb c (l.foldl (exec I.oracle (fun _ => false) noExt) y) := by
  have hfr := rt_fold_frame (O := I.oracle) (ω := fun _ => false) (ξ := noExt) l hg y
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have nN : ∀ r, r / 100 ∉ bsRoot → ∀ i ∈ l, r ∉ wN i := fun r hr i hi hri => hr (hN i hi r hri).1
  have nL : ∀ r, r / 100 ∉ bsRoot → ∀ i ∈ l, r ∉ wL i := fun r hr i hi hri => hr (hL i hi r hri)
  have nA : ∀ r, r / 100 ∉ bsRoot → ∀ i ∈ l, r ∉ wA i := fun r hr i hi hri => hr (hA i hi r hri)
  have e1 : ∀ r, r = 1001 ∨ r = 1004 ∨ r = 1005 → ∀ i ∈ l, r ∉ wN i := by
    rintro r hr i hi hri
    obtain ⟨-, a, b, d⟩ := hN i hi r hri
    omega
  have eLm := hfr.2.2.2.2.1
  have eNm := hfr.2.2.2.2.2.2 hM
  refine ⟨fun j hj => ?_, fun j hj => ?_, ?_, rt_lab_fold hO l y h4, ?_, ?_, ?_, ?_⟩
  · rw [hfr.1 j (nN j hj)]; exact h1 j hj
  · rw [hfr.2.1 j (nL j hj), hfr.2.2.1 j (nA j hj)]; exact h2 j hj
  · rw [hfr.2.2.2.1]; exact h3
  · unfold RF at h5 ⊢; rw [eLm, eNm]; exact h5
  · rw [hfr.1 1004 (e1 _ (by omega))]; exact h6
  · rw [hfr.1 1005 (e1 _ (by omega))]; exact h7
  · rw [hfr.1 1005 (e1 _ (by omega)), hfr.1 1001 (e1 _ (by omega))]; exact h8

theorem rt_RI_set {Δ : ℕ} {lam : ℚ} {I : LocalInstance} {v0 : I.vertices} {lb : ℕ}
    {c y : Config} (h : RI Δ lam I v0 lb c y) (v : ℕ) (hv : v ≤ 1) :
    RI Δ lam I v0 lb c
        ([Instr.nconst 1001 v, .nconst 1005 1].foldl (exec I.oracle (fun _ => false) noExt) y) ∧
      ([Instr.nconst 1001 v, .nconst 1005 1].foldl
        (exec I.oracle (fun _ => false) noExt) y).N 1005 = 1 ∧
      ([Instr.nconst 1001 v, .nconst 1005 1].foldl
        (exec I.oracle (fun _ => false) noExt) y).N 1001 = v := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  simp only [List.foldl_cons, List.foldl_nil, exec, Config.next, Config.charge]
  refine ⟨⟨fun j hj => ?_, h2, h3, h4, h5, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have a : j ≠ 1001 := by rintro rfl; exact hj (by decide)
    have b : j ≠ 1005 := by rintro rfl; exact hj (by decide)
    simp only [Function.update_apply, if_neg a, if_neg b]; exact h1 j hj
  · simp [Function.update_apply, h6]
  · simp [Function.update_apply]
  · simp [Function.update_apply, hv]
  · simp [Function.update_apply]
  · simp [Function.update_apply]

theorem rt_RI_bern {Δ : ℕ} {lam : ℚ} {I : LocalInstance} {v0 : I.vertices} {lb : ℕ}
    {c y y' : Config} (h : RI Δ lam I v0 lb c y) (hR : RegFrame [bBern] [] y y') (hM : MemEq y y')
    (hl : LabOK lb y') : RI Δ lam I v0 lb c y' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hsub : ∀ b ∈ [bBern], b ∈ bsRoot := by decide
  have k : ∀ j, j / 100 ∉ bsRoot → j / 100 ∉ [bBern] := fun j hj e => hj (hsub _ e)
  have e : ∀ j, j / 100 = 10 → y'.N j = y.N j := fun j hj => hR.1 j (by rw [hj]; decide) (by simp)
  refine ⟨fun j hj => (hR.1 j (k j hj) (by simp)).trans (h1 j hj), fun j hj => ?_,
    hR.2.2.trans h3, hl, ?_, ?_, ?_, ?_⟩
  · rw [(hR.2.1 j (k j hj)).1, (hR.2.1 j (k j hj)).2]; exact h2 j hj
  · unfold RF at h5 ⊢; rw [hM.1, hM.2.1]; exact h5
  · rw [e 1004 (by decide)]; exact h6
  · rw [e 1005 (by decide)]; exact h7
  · rw [e 1005 (by decide), e 1001 (by decide)]; exact h8

theorem rt_RJ_q {Δ : ℕ} {lam : ℚ} {I : LocalInstance} {v0 : I.vertices} {lb : ℕ}
    (hI : ValidInput I Δ) {c x w : Config} (h : RJ Δ lam I v0 lb c x)
    (hw : RegFrame bsQ [] x w ∧ MemBelow (fb Δ 1) x w ∧ w.N 901 ≤ 1 ∧ LabOK lb w) :
    RJ Δ lam I v0 lb c w ∧ w.N 1006 = x.N 1006 := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, h05, h06⟩ := h
  obtain ⟨⟨r1, r2, r3⟩, hm, -, hl⟩ := hw
  have hsub : ∀ b ∈ bsQ, b ∈ bsRoot := by decide
  have k : ∀ j, j / 100 ∉ bsRoot → j / 100 ∉ bsQ := fun j hj e => hj (hsub _ e)
  have e : ∀ j, j / 100 = 10 → w.N j = x.N j := fun j hj => r1 j (by rw [hj]; decide) (by simp)
  refine ⟨⟨⟨fun j hj => (r1 j (k j hj) (by simp)).trans (h1 j hj), fun j hj => ?_, r3.trans h3, hl,
    rt_RF_mem hI h5 (fun a ha => ⟨(hm a ha).1, fun _ => (hm a ha).2.1⟩), ?_, ?_, ?_⟩, ?_, ?_⟩,
    e 1006 (by decide)⟩
  · rw [(r2 j (k j hj)).1, (r2 j (k j hj)).2]; exact h2 j hj
  · rw [e 1004 (by decide)]; exact h6
  · rw [e 1005 (by decide)]; exact h7
  · rw [e 1005 (by decide), e 1001 (by decide)]; exact h8
  · rw [e 1005 (by decide)]; exact h05
  · rw [e 1006 (by decide)]; exact h06

theorem rt_RJ_add6 {Δ : ℕ} {lam : ℚ} {I : LocalInstance} {v0 : I.vertices} {lb : ℕ}
    (hO : OracleOK I.oracle Δ lb) {c w : Config} (hP : ParamsOK Δ lam c)
    (h : RJ Δ lam I v0 lb c w) (s : ℕ) (hv : w.N s + 1 ≤ (rtOns I v0).length + 1) :
    RJ Δ lam I v0 lb c ([Instr.add 1006 s rONE].foldl (exec I.oracle (fun _ => false) noExt) w) ∧
      ([Instr.add 1006 s rONE].foldl (exec I.oracle (fun _ => false) noExt) w).N 1006 =
        w.N s + 1 := by
  have hONE := (rt_RI_params hP h.1).2.1
  have hRI := rt_RI_fold (c := c) hO [Instr.add 1006 s rONE]
    (by intro i hi; simp only [List.mem_singleton] at hi; subst hi; rfl)
    (by
      intro i hi r hr
      simp only [List.mem_singleton] at hi; subst hi
      simp only [wN, List.mem_singleton] at hr; subst hr; decide)
    (by intro i hi r hr; simp only [List.mem_singleton] at hi; subst hi; simp [wL] at hr)
    (by intro i hi r hr; simp only [List.mem_singleton] at hi; subst hi; simp [wA] at hr)
    (by intro i hi; simp only [List.mem_singleton] at hi; subst hi; rfl) h.1
  have e6 : ([Instr.add 1006 s rONE].foldl (exec I.oracle (fun _ => false) noExt) w).N 1006 =
      w.N s + 1 := by
    simp [exec, Config.next, Config.charge, hONE]
  have e5 : ([Instr.add 1006 s rONE].foldl (exec I.oracle (fun _ => false) noExt) w).N 1005 =
      w.N 1005 := by
    simp [exec, Config.next, Config.charge, Function.update_apply]
  exact ⟨⟨hRI, e5.trans h.2.1, by rw [e6]; exact hv⟩, e6⟩

theorem rt_cur (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (v0 : I.vertices) (lb : ℕ)
    (hI : ValidInput I Δ) (hO : OracleOK I.oracle Δ lb) {c y : Config} (hP : ParamsOK Δ lam c)
    (h : RJ Δ lam I v0 lb c y) (hi : y.N 1006 < (rtOns I v0).length) :
    RJ Δ lam I v0 lb c (rCur.foldl (exec I.oracle (fun _ => false) noExt) y) ∧
    (rCur.foldl (exec I.oracle (fun _ => false) noExt) y).N 1006 = y.N 1006 ∧
    QH Δ lam I v0 lb (rCur.foldl (exec I.oracle (fun _ => false) noExt) y) (y.N 1006) ∧
    DCost y (rCur.foldl (exec I.oracle (fun _ => false) noExt) y) (5 * Ch (Vr Δ lam))
      (5 * (Ch (Vr Δ lam) + lb)) := by
  have hPy := rt_RI_params hP h.1
  have hONE : y.N 14 = 1 := hPy.2.1
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, h05, h06⟩ := h
  have hlen := rt_d_le Δ I v0 hI
  have hfr := rt_fold_frame (O := I.oracle) (ω := fun _ => false) (ξ := noExt) rCur (by decide) y
  have hwN : ∀ i ∈ rCur, ∀ r ∈ wN i, r / 100 ∈ bsRoot := by decide
  have hwA : ∀ i ∈ rCur, ∀ r ∈ wA i, r / 100 ∈ bsRoot := by decide
  have nN : ∀ r, r / 100 ∉ bsRoot → ∀ i ∈ rCur, r ∉ wN i := fun r hr i hi hri => hr (hwN i hi r hri)
  have nA : ∀ r, r / 100 ∉ bsRoot → ∀ i ∈ rCur, r ∉ wA i := fun r hr i hi hri => hr (hwA i hi r hri)
  have nL : ∀ r, ∀ i ∈ rCur, r ∉ wL i := by intro r i hi; simp [rCur] at hi; rcases hi with h | h | h | h | h <;> subst h <;> simp [wL]
  have eLm := hfr.2.2.2.2.1
  have eNm : ∀ a, a ≠ 1 → (rCur.foldl (exec I.oracle (fun _ => false) noExt) y).Nm a = y.Nm a := by
    intro a ha
    simp [rCur, exec, Config.next, Config.charge, Function.update_apply, ha]
  have eNm1 : (rCur.foldl (exec I.oracle (fun _ => false) noExt) y).Nm 1 = y.N 1006 + 1 := by
    simp [rCur, exec, Config.next, Config.charge, Function.update_apply, hONE]
  have e900 : (rCur.foldl (exec I.oracle (fun _ => false) noExt) y).N 900 = y.N 1006 := by
    simp [rCur, exec, Config.next, Config.charge, Function.update_apply]
  have e10 : ∀ j, j = 1001 ∨ j = 1004 ∨ j = 1005 ∨ j = 1006 →
      (rCur.foldl (exec I.oracle (fun _ => false) noExt) y).N j = y.N j := by
    intro j hj
    refine hfr.1 j ?_
    intro i hi hri
    simp [rCur] at hi
    rcases hi with h | h | h | h | h <;> subst h <;> simp [wN] at hri <;> omega
  have hRI : RI Δ lam I v0 lb c (rCur.foldl (exec I.oracle (fun _ => false) noExt) y) := by
    refine ⟨fun j hj => (hfr.1 j (nN j hj)).trans (h1 j hj), fun j hj => ?_, hfr.2.2.2.1.trans h3,
      rt_lab_fold hO rCur y h4,
      rt_RF_mem hI h5 (fun a _ => ⟨by rw [eLm], fun ha => eNm a ha⟩), ?_, ?_, ?_⟩
    · rw [hfr.2.1 j (nL j), hfr.2.2.1 j (nA j hj)]; exact h2 j hj
    · rw [e10 1004 (by omega)]; exact h6
    · rw [e10 1005 (by omega)]; exact h7
    · rw [e10 1005 (by omega), e10 1001 (by omega)]; exact h8
  refine ⟨⟨hRI, by rw [e10 1005 (by omega)]; exact h05, by rw [e10 1006 (by omega)]; exact h06⟩,
    e10 1006 (by omega), ⟨rt_RI_params hP hRI, hRI.2.2.2.1, hRI.2.2.2.2.1, e900, hi, eNm1⟩, ?_⟩
  refine rt_fold_cost' (Vr Δ lam) lb I.oracle rCur y ?_
  simp [OpsAll, rCur, OpsLe, exec, Config.next, Config.charge, Function.update_apply, hONE]
  unfold Vr
  omega

theorem rt_R_nonneg (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (v0 : I.vertices)
    (hs : Standing Δ lam) (hI : ValidInput I Δ) (hv0 : v0 ∉ ctxD I []) (t : ℕ)
    (ht : t < (rtOns I v0).length) : 0 ≤ rtR lam I v0 t :=
  le_trans (by exact_mod_cast (params_facts Δ lam hs).2.2.1.le)
    (rt_child Δ lam I v0 hs hI hv0 t ht).2.2.2.2.2.1

theorem rt_Qt_bounds (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (v0 : I.vertices)
    (hs : Standing Δ lam) (hI : ValidInput I Δ) (hv0 : v0 ∉ ctxD I []) (j : ℕ) :
    0 ≤ Qt lam I v0 j ∧ Qt lam I v0 j ≤ 1 := by
  unfold Qt
  constructor
  · apply Finset.prod_nonneg
    intro t ht
    have := rt_R_nonneg Δ lam I v0 hs hI hv0 t (Finset.mem_Ico.1 ht).2
    positivity
  · apply Finset.prod_le_one
    · intro t ht
      have := rt_R_nonneg Δ lam I v0 hs hI hv0 t (Finset.mem_Ico.1 ht).2
      positivity
    · intro t ht
      have := rt_R_nonneg Δ lam I v0 hs hI hv0 t (Finset.mem_Ico.1 ht).2
      exact inv_le_one_of_one_le₀ (by linarith)

theorem rt_Qt_len (lam : ℚ) (I : LocalInstance) (v0 : I.vertices) :
    Qt lam I v0 (rtOns I v0).length = 1 := by
  simp [Qt]

theorem rt_Qt_succ (lam : ℚ) (I : LocalInstance) (v0 : I.vertices) (i : ℕ)
    (hi : i < (rtOns I v0).length) :
    Qt lam I v0 i = (1 + rtR lam I v0 i)⁻¹ * Qt lam I v0 (i + 1) := by
  unfold Qt
  rw [Finset.prod_eq_prod_Ico_succ_bot hi]

theorem rt_Qt_zero (lam : ℚ) (I : LocalInstance) (v0 : I.vertices) :
    Qt lam I v0 0 = ∏ i ∈ Finset.range (rtOns I v0).length, (1 + rtR lam I v0 i)⁻¹ := by
  unfold Qt
  rw [Finset.range_eq_Ico]

theorem rt_inner_alg (R q : ℝ) (hR : 0 ≤ R) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (F0 V : ENNReal) :
    ENNReal.ofReal (1 / (1 + R)) * (ENNReal.ofReal q * F0 + ENNReal.ofReal (1 - q) * V) +
      ENNReal.ofReal (R / (1 + R)) * V ≤
    ENNReal.ofReal ((1 + R)⁻¹ * q) * F0 + ENNReal.ofReal (1 - (1 + R)⁻¹ * q) * V := by
  have hp : (0 : ℝ) ≤ 1 / (1 + R) := by positivity
  have hr : (0 : ℝ) ≤ R / (1 + R) := by positivity
  have h1q : (0 : ℝ) ≤ 1 - q := by linarith
  rw [rt_lc_mul _ _ _ hp hq0 h1q]
  have hpq : (0 : ℝ) ≤ 1 / (1 + R) * (1 - q) := mul_nonneg hp h1q
  calc _ = ENNReal.ofReal (1 / (1 + R) * q) * F0 +
        ENNReal.ofReal (1 / (1 + R) * (1 - q) + R / (1 + R)) * V := by
        rw [ENNReal.ofReal_add hpq hr, add_mul]; ring
    _ ≤ _ := by
        have n : (1 : ℝ) + R ≠ 0 := by linarith
        apply rt_lc_le
        · apply le_of_eq; field_simp
        · apply le_of_eq; field_simp; ring

theorem rt_o_combine (a b c d q h q' h' : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hq : 0 ≤ q) (hh : 0 ≤ h)
    (h1 : a + b * d * q ≤ q') (h0 : b * c + b * d * h ≤ h') (F1 F0 : ENNReal) :
    ENNReal.ofReal a * F1 + ENNReal.ofReal b * (ENNReal.ofReal c * F0 + ENNReal.ofReal d *
      (ENNReal.ofReal q * F1 + ENNReal.ofReal h * F0))
      ≤ ENNReal.ofReal q' * F1 + ENNReal.ofReal h' * F0 := by
  have hbd : 0 ≤ b * d := mul_nonneg hb hd
  have hbc : 0 ≤ b * c := mul_nonneg hb hc
  have hbdq : 0 ≤ b * d * q := mul_nonneg hbd hq
  have hbdh : 0 ≤ b * d * h := mul_nonneg hbd hh
  have E1 : ENNReal.ofReal (a + b * d * q) = ENNReal.ofReal a +
      ENNReal.ofReal b * ENNReal.ofReal d * ENNReal.ofReal q := by
    rw [ENNReal.ofReal_add ha hbdq, ENNReal.ofReal_mul hbd, ENNReal.ofReal_mul hb]
  have E0 : ENNReal.ofReal (b * c + b * d * h) =
      ENNReal.ofReal b * ENNReal.ofReal c + ENNReal.ofReal b * ENNReal.ofReal d * ENNReal.ofReal h := by
    rw [ENNReal.ofReal_add hbc hbdh, ENNReal.ofReal_mul hbd, ENNReal.ofReal_mul hb,
      ENNReal.ofReal_mul hb]
  calc _ = ENNReal.ofReal (a + b * d * q) * F1 + ENNReal.ofReal (b * c + b * d * h) * F0 := by
        rw [E1, E0]; ring
    _ ≤ _ := by
      gcongr
      all_goals first | exact h1 | exact h0

theorem rt_outer_alg (α β : ℕ) (hα : 0 < α) (hβ : 0 < β) (R : ℝ) (hR : 0 ≤ R)
    (hQ1 : R * β / α ≤ 1) (F1 F0 : ENNReal) :
    (β : ENNReal) / ((α + β : ℕ) : ENNReal) * F1 +
      ((α + β - β : ℕ) : ENNReal) / ((α + β : ℕ) : ENNReal) *
        (ENNReal.ofReal (R * β / α) * F0 + ENNReal.ofReal (1 - R * β / α) *
          (ENNReal.ofReal (1 / (1 + R)) * F1 + ENNReal.ofReal (R / (1 + R)) * F0)) ≤
    ENNReal.ofReal (1 / (1 + R)) * F1 + ENNReal.ofReal (R / (1 + R)) * F0 := by
  have e1 : α + β - β = α := by omega
  rw [e1, rt_div_ofReal β (α + β) (by omega), rt_div_ofReal α (α + β) (by omega)]
  have hαr : (0 : ℝ) < α := by exact_mod_cast hα
  have hβr : (0 : ℝ) < β := by exact_mod_cast hβ
  have n1 : (α : ℝ) + β ≠ 0 := by linarith
  have n3 : (α : ℝ) ≠ 0 := by linarith
  have n4 : (1 : ℝ) + R ≠ 0 := by linarith
  apply rt_o_combine
  · positivity
  · positivity
  · positivity
  · linarith
  · exact div_nonneg zero_le_one (by linarith)
  · exact div_nonneg hR (by linarith)
  · apply le_of_eq
    push_cast
    field_simp
    ring
  · apply le_of_eq
    push_cast
    field_simp
    ring

open Classical in

noncomputable def Wv (lam : ℚ) (I : LocalInstance) (v0 : I.vertices) (F0 V : ENNReal) (k : ℕ) :
    ENNReal :=
  if k ≤ (rtOns I v0).length then
    ENNReal.ofReal (Qt lam I v0 k) * F0 + ENNReal.ofReal (1 - Qt lam I v0 k) * V
  else V

open Classical in
noncomputable def Xin (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (v0 : I.vertices) (lb : ℕ)
    (c : Config) (F0 V : ENNReal) (y : Config) : ENNReal :=
  if RJ Δ lam I v0 lb c y then Wv lam I v0 F0 V (y.N 1006) else ⊤

open Classical in
noncomputable def Xout (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (v0 : I.vertices) (lb : ℕ)
    (c : Config) (V : ENNReal) (f : Config → ENNReal) (y : Config) : ENNReal :=
  if y.N 1005 = 0 then (if RI Δ lam I v0 lb c y then V else ⊤)
  else f (jmpC (Cond.after (.njz 1005) y))

noncomputable def VV (R : ℝ) (F1 F0 : ENNReal) : ENNReal :=
  ENNReal.ofReal (1 / (1 + R)) * F1 + ENNReal.ofReal (R / (1 + R)) * F0

theorem rt_Xin_eq (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (v0 : I.vertices) (lb : ℕ)
    (c : Config) (F0 V : ENNReal) (z : Config) (h : RJ Δ lam I v0 lb c z) {k : ℕ}
    (hk : z.N 1006 = k) : Xin Δ lam I v0 lb c F0 V z = Wv lam I v0 F0 V k := by
  unfold Xin; rw [if_pos h, hk]

theorem rt_Xout_exit (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (v0 : I.vertices) (lb : ℕ)
    {f : Config → ENNReal} (hf : Insens bsRoot [1001] 0 f) (c : Config) (V : ENNReal)
    (z : Config) (h : RI Δ lam I v0 lb c z) (h5 : z.N 1005 = 1) {b : ℕ} (hb : z.N 1001 = b) :
    Xout Δ lam I v0 lb c V f (jmpC (jmpC z)) = f (setN c 1001 b) := by
  unfold Xout
  rw [if_neg (show ¬ (jmpC (jmpC z)).N 1005 = 0 by show ¬ z.N 1005 = 0; omega)]
  exact rt_RI_f hf (w := jmpC (Cond.after (.njz 1005) (jmpC (jmpC z)))) h hb

theorem r_ibody_law (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (v0 : I.vertices) (lb : ℕ)
    (hs : Standing Δ lam) (hI : ValidInput I Δ) (hO : OracleOK I.oracle Δ lb)
    (hv0 : v0 ∉ ctxD I []) {bern fac : Stmt} {C : ℕ → ℕ} {Kf : ℕ} (hB : BernOK bern C)
    (hF : FacOK Δ lam fac Kf) {c : Config} (hP : ParamsOK Δ lam c) (F0 V : ENNReal)
    (y : Config) (h : RJ Δ lam I v0 lb c y) (hi : y.N 1006 < (rtOns I v0).length) :
    Ep I.oracle noExt (rIBody bern fac) (fun c' => Xin Δ lam I v0 lb c F0 V (jmpC c')) y ≤
      Wv lam I v0 F0 V (y.N 1006) := by
  obtain ⟨hRJ, e6, hQH, -⟩ := rt_cur Δ lam I v0 lb hI hO hP h hi
  unfold rIBody
  rw [Ep_dexec_seq (rt_dexec_insSeq rCur (rt_noflip rCur (by decide)) y)]
  generalize rCur.foldl (exec I.oracle (fun _ => false) noExt) y = x at hRJ e6 hQH
  have hR := rt_R_nonneg Δ lam I v0 hs hI hv0 _ hi
  have hQb := rt_Qt_bounds Δ lam I v0 hs hI hv0 (y.N 1006 + 1)
  refine (rt_call_le (bs := bsQ) (outs := [901]) (lo := fb Δ 1) (out := 901) (by simp)
    (q_done Δ lam I v0 lb hs hI hO hv0 hB hF x _ hQH)
    (fun F hF' => q_law Δ lam I v0 lb hs hI hO hv0 hB hF x _ hQH F hF')
    (A1 := Wv lam I v0 F0 V (y.N 1006 + 1)) (A0 := V) ?_).trans ?_
  · intro w hw
    obtain ⟨hRJw, e6w⟩ := rt_RJ_q hI hRJ hw
    have e4 : (Cond.after (.njz 901) w).N 1004 = (rtOns I v0).length := hRJw.1.2.2.2.2.2.1
    have e6' : (Cond.after (.njz 901) w).N 1006 = y.N 1006 := e6w.trans e6
    rw [Ep_ite]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hw.2.2.1 with h0 | h1
    · have hh : (Cond.njz 901).holds w = true := by simp [Cond.holds, h0]
      rw [if_pos hh, if_neg (by omega)]
      obtain ⟨hz, hz6⟩ := rt_RJ_add6 (w := Cond.after (.njz 901) w) hO hP hRJw 1004 (by omega)
      rw [DExec.Ep_eq (rt_dexec_insSeq _ (rt_noflip _ (by decide)) _)]
      rw [rt_Xin_eq Δ lam I v0 lb c F0 V (jmpC ([Instr.add 1006 1004 rONE].foldl
        (exec I.oracle (fun _ => false) noExt) (Cond.after (.njz 901) w))) hz hz6, e4]
      unfold Wv
      rw [if_neg (by omega)]
    · have hh : (Cond.njz 901).holds w = false := by simp [Cond.holds, h1]
      rw [if_neg (by rw [hh]; decide), if_pos h1]
      obtain ⟨hz, hz6⟩ := rt_RJ_add6 (w := Cond.after (.njz 901) w) hO hP hRJw 1006 (by omega)
      rw [DExec.Ep_eq (rt_dexec_insSeq _ (rt_noflip _ (by decide)) _)]
      rw [rt_Xin_eq Δ lam I v0 lb c F0 V (jmpC (jmpC ([Instr.add 1006 1006 rONE].foldl
        (exec I.oracle (fun _ => false) noExt) (Cond.after (.njz 901) w)))) hz hz6, e6']
  · unfold Wv
    rw [if_pos (by omega), if_pos (by omega), rt_Qt_succ lam I v0 (y.N 1006) hi]
    exact rt_inner_alg _ _ hR hQb.1 hQb.2 F0 V

theorem r_after_law (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (v0 : I.vertices) (lb : ℕ)
    {f : Config → ENNReal} (hf : Insens bsRoot [1001] 0 f) {c : Config} (V : ENNReal)
    (y : Config) (h : RJ Δ lam I v0 lb c y) (hn : ¬ y.N 1006 < y.N 1004) :
    Ep I.oracle noExt rAfter (fun c' => Xout Δ lam I v0 lb c V f (jmpC c')) y ≤
      Wv lam I v0 (f (setN c 1001 0)) V (y.N 1006) := by
  have h4 : y.N 1004 = (rtOns I v0).length := h.1.2.2.2.2.2.1
  have h6 := h.2.2
  unfold rAfter
  rw [Ep_ite]
  by_cases hlt : y.N 1004 < y.N 1006
  · have hh : (Cond.njlt 1004 1006).holds y = true := by simp [Cond.holds, hlt]
    rw [if_pos hh, rt_Ep_skip]
    have e : Xout Δ lam I v0 lb c V f (jmpC (Cond.after (.njlt 1004 1006) y)) = V := by
      unfold Xout
      rw [if_pos (show (jmpC (Cond.after (.njlt 1004 1006) y)).N 1005 = 0 from h.2.1),
        if_pos (show RI Δ lam I v0 lb c (jmpC (Cond.after (.njlt 1004 1006) y)) from h.1)]
    rw [e]
    unfold Wv
    rw [if_neg (by omega)]
  · have hh : (Cond.njlt 1004 1006).holds y = false := by simp [Cond.holds, hlt]
    rw [if_neg (by rw [hh]; decide)]
    have e6 : y.N 1006 = (rtOns I v0).length := by omega
    obtain ⟨hw, hw5, hw1⟩ := rt_RI_set (y := Cond.after (.njlt 1004 1006) y) h.1 0 (by norm_num)
    rw [DExec.Ep_eq (rt_dexec_insSeq _ (rt_noflip _ (by decide)) _)]
    rw [rt_Xout_exit Δ lam I v0 lb hf c V _ hw hw5 hw1, e6]
    unfold Wv
    rw [if_pos le_rfl, rt_Qt_len]
    simp

theorem r_inner_law (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (v0 : I.vertices) (lb : ℕ)
    (hs : Standing Δ lam) (hI : ValidInput I Δ) (hO : OracleOK I.oracle Δ lb)
    (hv0 : v0 ∉ ctxD I []) {bern fac : Stmt} {C : ℕ → ℕ} {Kf : ℕ} (hB : BernOK bern C)
    (hF : FacOK Δ lam fac Kf) {f : Config → ENNReal} (hf : Insens bsRoot [1001] 0 f)
    {c : Config} (hP : ParamsOK Δ lam c) (V : ENNReal) (y : Config) :
    Ep I.oracle noExt (rInner bern fac)
      (fun z => Ep I.oracle noExt rAfter (fun c' => Xout Δ lam I v0 lb c V f (jmpC c')) z) y ≤
      Xin Δ lam I v0 lb c (f (setN c 1001 0)) V y := by
  refine Ep_loop_park (.njlt 1006 1004) (rIBody bern fac) _ _ ?_ ?_ y
  · intro y hy
    have hlt : y.N 1006 < y.N 1004 := by simpa [Cond.holds] using hy
    by_cases hR : RJ Δ lam I v0 lb c y
    · have e : Xin Δ lam I v0 lb c (f (setN c 1001 0)) V y =
          Wv lam I v0 (f (setN c 1001 0)) V (y.N 1006) := by unfold Xin; rw [if_pos hR]
      rw [e]
      have h4 := hR.1.2.2.2.2.2.1
      exact r_ibody_law Δ lam I v0 lb hs hI hO hv0 hB hF hP _ V (Cond.after (.njlt 1006 1004) y)
        hR (by show y.N 1006 < _; omega)
    · have e : Xin Δ lam I v0 lb c (f (setN c 1001 0)) V y = ⊤ := by unfold Xin; rw [if_neg hR]
      rw [e]; exact le_top
  · intro y hy
    have hn : ¬ y.N 1006 < y.N 1004 := by simpa [Cond.holds] using hy
    by_cases hR : RJ Δ lam I v0 lb c y
    · unfold Xin; rw [if_pos hR]
      exact r_after_law Δ lam I v0 lb hf V (jmpC (Cond.after (.njlt 1006 1004) y)) hR hn
    · unfold Xin; rw [if_neg hR]; exact le_top

theorem r_body_law (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (v0 : I.vertices) (lb : ℕ)
    (hs : Standing Δ lam) (hI : ValidInput I Δ) (hO : OracleOK I.oracle Δ lb)
    (hv0 : v0 ∉ ctxD I []) {bern fac : Stmt} {C : ℕ → ℕ} {Kf : ℕ} (hB : BernOK bern C)
    (hF : FacOK Δ lam fac Kf) {f : Config → ENNReal} (hf : Insens bsRoot [1001] 0 f)
    {c : Config} (hP : ParamsOK Δ lam c) (R : ℝ) (hR : 0 ≤ R)
    (hQ : Qt lam I v0 0 = R * lam.den / lam.num.toNat)
    (y : Config) (h : RI Δ lam I v0 lb c y) (h5 : y.N 1005 = 0) :
    Ep I.oracle noExt (rBody bern fac) (fun c' => Xout Δ lam I v0 lb c
      (VV R (f (setN c 1001 1)) (f (setN c 1001 0))) f (jmpC c')) y ≤
      VV R (f (setN c 1001 1)) (f (setN c 1001 0)) := by
  have hPy := rt_RI_params hP h
  have hA : y.N 2 = lam.num.toNat := hPy.2.2.2.1
  have hBd : y.N 3 = lam.den := hPy.2.2.2.2.1
  have hα : 0 < lam.num.toNat := by
    have hl := GL_lam lam hs.2.1
    by_contra h0
    have : lam.num.toNat = 0 := by omega
    rw [this] at hl
    simp at hl
    exact absurd hs.2.1 (by rw [← hl]; exact lt_irrefl 0)
  have hβ : 0 < lam.den := lam.den_pos
  have hQ1 := rt_RI_fold (c := c) hO [Instr.ncopy 400 rB, .add 401 rA rB] (by decide) (by decide)
    (by decide) (by decide) (by decide) h
  have v400 : ([Instr.ncopy 400 rB, .add 401 rA rB].foldl
      (exec I.oracle (fun _ => false) noExt) y).N 400 = lam.den := by
    simp [exec, Config.next, Config.charge, Function.update_apply, hBd]
  have v401 : ([Instr.ncopy 400 rB, .add 401 rA rB].foldl
      (exec I.oracle (fun _ => false) noExt) y).N 401 = lam.num.toNat + lam.den := by
    simp [exec, Config.next, Config.charge, Function.update_apply, hBd, hA]
  have v1005 : ([Instr.ncopy 400 rB, .add 401 rA rB].foldl
      (exec I.oracle (fun _ => false) noExt) y).N 1005 = 0 := by
    simp [exec, Config.next, Config.charge, Function.update_apply, h5]
  unfold rBody
  rw [Ep_dexec_seq (rt_dexec_insSeq [Instr.ncopy 400 rB, .add 401 rA rB]
    (rt_noflip [Instr.ncopy 400 rB, .add 401 rA rB] (by decide)) y)]
  generalize [Instr.ncopy 400 rB, .add 401 rA rB].foldl (exec I.oracle (fun _ => false) noExt) y
    = y1 at hQ1 v400 v401 v1005
  refine (rt_bern_call hB hO hQ1.2.2.2.1 (by rw [v400, v401]; omega) (by rw [v401]; omega)
    (A1 := f (setN c 1001 1))
    (A0 := Wv lam I v0 (f (setN c 1001 0)) (VV R (f (setN c 1001 1)) (f (setN c 1001 0))) 0)
    ?_).trans ?_
  · intro c' hR' hM hb hl
    have hQ' := rt_RI_bern hQ1 hR' hM hl
    have h1005 : c'.N 1005 = 0 := by rw [hR'.1 1005 (by decide) (by simp), v1005]
    rw [Ep_ite]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb with h0 | h1
    · have hh : (Cond.njz 402).holds c' = true := by simp [Cond.holds, h0]
      rw [if_pos hh, if_neg (by omega)]
      have hRI2 := rt_RI_fold (c := c) hO [Instr.nconst 1006 0] (by decide) (by decide)
        (by decide) (by decide) (by decide) (y := Cond.after (.njz 402) c') hQ'
      have v6 : ([Instr.nconst 1006 0].foldl (exec I.oracle (fun _ => false) noExt)
          (Cond.after (.njz 402) c')).N 1006 = 0 := by
        simp [exec, Config.next, Config.charge]
      have v5 : ([Instr.nconst 1006 0].foldl (exec I.oracle (fun _ => false) noExt)
          (Cond.after (.njz 402) c')).N 1005 = 0 := by
        simp [exec, Config.next, Config.charge, Function.update_apply]; exact h1005
      have hRJ2 : RJ Δ lam I v0 lb c ([Instr.nconst 1006 0].foldl
          (exec I.oracle (fun _ => false) noExt) (Cond.after (.njz 402) c')) :=
        ⟨hRI2, v5, by rw [v6]; omega⟩
      rw [Ep_dexec_seq (rt_dexec_insSeq [Instr.nconst 1006 0] (rt_noflip _ (by decide)) _), Ep_seq]
      exact (r_inner_law Δ lam I v0 lb hs hI hO hv0 hB hF hf hP _ _).trans
        (le_of_eq (rt_Xin_eq Δ lam I v0 lb c _ _ _ hRJ2 v6))
    · have hh : (Cond.njz 402).holds c' = false := by simp [Cond.holds, h1]
      rw [if_neg (by rw [hh]; decide), if_pos h1]
      obtain ⟨hw, hw5, hw1⟩ := rt_RI_set (y := Cond.after (.njz 402) c') hQ' 1 le_rfl
      rw [DExec.Ep_eq (rt_dexec_insSeq _ (rt_noflip _ (by decide)) _)]
      rw [rt_Xout_exit Δ lam I v0 lb hf c _ _ hw hw5 hw1]
  · have hQb := (rt_Qt_bounds Δ lam I v0 hs hI hv0 0).2
    rw [v400, v401]
    unfold Wv VV
    rw [if_pos (Nat.zero_le _), hQ]
    rw [hQ] at hQb
    exact rt_outer_alg _ _ hα hβ R hR hQb _ _

theorem r_outer_law (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (v0 : I.vertices) (lb : ℕ)
    (hs : Standing Δ lam) (hI : ValidInput I Δ) (hO : OracleOK I.oracle Δ lb)
    (hv0 : v0 ∉ ctxD I []) {bern fac : Stmt} {C : ℕ → ℕ} {Kf : ℕ} (hB : BernOK bern C)
    (hF : FacOK Δ lam fac Kf) {f : Config → ENNReal} (hf : Insens bsRoot [1001] 0 f)
    {c : Config} (hP : ParamsOK Δ lam c) (R : ℝ) (hR : 0 ≤ R)
    (hQ : Qt lam I v0 0 = R * lam.den / lam.num.toNat) (y : Config) :
    Ep I.oracle noExt (.loop (.njz 1005) (rBody bern fac)) f y ≤
      Xout Δ lam I v0 lb c (VV R (f (setN c 1001 1)) (f (setN c 1001 0))) f y := by
  refine Ep_loop_park (.njz 1005) (rBody bern fac) f _ ?_ ?_ y
  · intro y hy
    have h5 : y.N 1005 = 0 := by simpa [Cond.holds] using hy
    by_cases hR' : RI Δ lam I v0 lb c y
    · have e : Xout Δ lam I v0 lb c (VV R (f (setN c 1001 1)) (f (setN c 1001 0))) f y =
          VV R (f (setN c 1001 1)) (f (setN c 1001 0)) := by
        unfold Xout; rw [if_pos h5, if_pos hR']
      rw [e]
      exact r_body_law Δ lam I v0 lb hs hI hO hv0 hB hF hf hP R hR hQ
        (Cond.after (.njz 1005) y) hR' h5
    · have e : Xout Δ lam I v0 lb c (VV R (f (setN c 1001 1)) (f (setN c 1001 0))) f y = ⊤ := by
        unfold Xout; rw [if_pos h5, if_neg hR']
      rw [e]; exact le_top
  · intro y hy
    have h5 : y.N 1005 ≠ 0 := by simpa [Cond.holds] using hy
    unfold Xout; rw [if_neg h5]

noncomputable def NodeOK (Δ : ℕ) (lam : ℚ) (S : Stmt) (K : ℕ) : Prop :=
    ∀ (O : Oracle) (lb : ℕ) (c : Config),
      OracleOK O Δ lb → LabOK lb c → ParamsOK Δ lam c →
      let j := c.N (blk bNode 0)
      let k := kP Δ lam
      let L := ctxOf Δ c j
      let v := frV Δ c j
      let us := residO O Δ L v
      let rs := (childrenO O Δ L v).map fun cu => unfoldO O Δ lam k (hP Δ lam) cu.1 cu.2
      let Ss := rs.map (scaleS k)
      (∀ j' < j, frCur Δ c j' ≤ Δ + 1) →
      frOwn Δ c j ≤ maxR Δ lam → frSown Δ c j = scaleS k (frOwn Δ c j) →
      ∃ c', DExec O noExt S c c' ∧ RegFrame bsNode [] c c' ∧ MemBelow (fb Δ j) c c' ∧
        frV Δ c' j = v ∧ frUs Δ c' j = us ∧ frRs Δ c' j = rs ∧ frSs Δ c' j = Ss ∧
        frCur Δ c' j = 0 ∧
        (∀ o, 2 ≤ o → o < 8 → c'.Nm (fb Δ j + o) = c.Nm (fb Δ j + o)) ∧
        (∀ i < Δ, c'.Nm (fb Δ j + oAl Δ i) = c.Nm (fb Δ j + oAl Δ i)) ∧
        (c'.N (blk bNode 1), c'.N (blk bNode 2), c'.N (blk bNode 3), c'.N (blk bNode 4)) =
          locQ lam.num.toNat lam.den k (etaN Δ lam.num.toNat lam.den)
            (etaD Δ lam.num.toNat lam.den) (frOwn Δ c j) (frSown Δ c j) rs Ss ∧
        DCost c c' (K * (j + 1) ^ 2) (K * (lb + 1) * (j + 1) ^ 2)

theorem rt_alpha_pos (Δ : ℕ) (lam : ℚ) (hs : Standing Δ lam) : 0 < lam.num.toNat := by
  have hl := GL_lam lam hs.2.1
  by_contra h0
  have : lam.num.toNat = 0 := by omega
  rw [this] at hl
  simp at hl
  exact absurd hs.2.1 (by rw [← hl]; exact lt_irrefl 0)

theorem r_pre (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (lb : ℕ) (hs : Standing Δ lam)
    (hI : ValidInput I Δ) (hO : OracleOK I.oracle Δ lb) {node : Stmt} {Kn : ℕ}
    (hN : NodeOK Δ lam node Kn) (c : Config) (hv : c.Lm 0 ∈ I.vertices) (hL : LabOK lb c)
    (hP : ParamsOK Δ lam c) (hv0 : (⟨c.Lm 0, hv⟩ : I.vertices) ∉ ctxD I []) :
    ∃ cs cn ca, DExec I.oracle noExt (insSeq rSetup) c cs ∧
      DCost c cs (7 * Ch (Vr Δ lam)) (7 * (Ch (Vr Δ lam) + lb)) ∧
      DExec I.oracle noExt node cs cn ∧ DCost cs cn Kn (Kn * (lb + 1)) ∧
      DExec I.oracle noExt (insSeq rAfterNode) cn ca ∧
      DCost cn ca (3 * Ch (Vr Δ lam)) (3 * (Ch (Vr Δ lam) + lb)) ∧
      RI Δ lam I ⟨c.Lm 0, hv⟩ lb c ca ∧ ca.N 1005 = 0 := by
  have hZ : c.N 0 = 0 := hP.1
  have hlen := rt_d_le Δ I ⟨c.Lm 0, hv⟩ hI
  have hfr := rt_fold_frame (O := I.oracle) (ω := fun _ => false) (ξ := noExt) rSetup (by decide) c
  have hwN : ∀ i ∈ rSetup, ∀ r ∈ wN i, r / 100 ∈ bsRoot := by decide
  have hwA : ∀ i ∈ rSetup, ∀ r ∈ wA i, r / 100 ∈ bsRoot := by decide
  have hwL : ∀ i ∈ rSetup, ∀ r ∈ wL i, r / 100 ∈ bsRoot := by decide
  have s500 : (rSetup.foldl (exec I.oracle (fun _ => false) noExt) c).N (blk bNode 0) = 0 := by
    simp [rSetup, exec, Config.next, Config.charge, Function.update_apply, bNode]
  have sLm : (rSetup.foldl (exec I.oracle (fun _ => false) noExt) c).Lm = c.Lm := hfr.2.2.2.2.1
  have sNm4 : (rSetup.foldl (exec I.oracle (fun _ => false) noExt) c).Nm 4 = 0 := by
    simp [rSetup, exec, Config.next, Config.charge, Function.update_apply, hZ]
  have sNm5 : (rSetup.foldl (exec I.oracle (fun _ => false) noExt) c).Nm 5 = 0 := by
    simp [rSetup, exec, Config.next, Config.charge, Function.update_apply, hZ]
  have sN : ∀ j, j / 100 ∉ bsRoot → (rSetup.foldl (exec I.oracle (fun _ => false) noExt) c).N j
      = c.N j := fun j hj => hfr.1 j (fun i hi hri => hj (hwN i hi j hri))
  have sLA : ∀ j, j / 100 ∉ bsRoot → (rSetup.foldl (exec I.oracle (fun _ => false) noExt) c).L j
      = c.L j ∧ (rSetup.foldl (exec I.oracle (fun _ => false) noExt) c).A j = c.A j :=
    fun j hj => ⟨hfr.2.1 j (fun i hi hri => hj (hwL i hi j hri)),
      hfr.2.2.1 j (fun i hi hri => hj (hwA i hi j hri))⟩
  have sres := hfr.2.2.2.1
  have sLab := rt_lab_fold hO rSetup c hL
  have sP : ParamsOK Δ lam (rSetup.foldl (exec I.oracle (fun _ => false) noExt) c) :=
    rt_params_of hP (fun j hj => sN j (by rw [Nat.div_eq_of_lt (by omega)]; decide))
  have sD : DCost c (rSetup.foldl (exec I.oracle (fun _ => false) noExt) c) (7 * Ch (Vr Δ lam))
      (7 * (Ch (Vr Δ lam) + lb)) := by
    refine rt_fold_cost' (Vr Δ lam) lb I.oracle rSetup c ?_
    simp [OpsAll, rSetup, OpsLe, exec, Config.next, Config.charge, Function.update_apply, hZ]
    unfold Vr
    omega
  generalize hcs : rSetup.foldl (exec I.oracle (fun _ => false) noExt) c = cs at *
  have hfb0 : fb Δ 0 = 0 := by simp [fb]
  obtain ⟨cn, hDn, hRFn, -, hV, hU, hR, hS, -, -, -, -, hcost⟩ := hN I.oracle lb cs hO sLab sP
    (by intro j' hj'; rw [s500] at hj'; omega)
    (by
      show frOwn Δ cs (cs.N (blk bNode 0)) ≤ maxR Δ lam
      rw [s500]
      show cs.Nm (fb Δ 0 + 4) ≤ _
      rw [hfb0, zero_add, sNm4]; exact Nat.zero_le _)
    (by
      show frSown Δ cs (cs.N (blk bNode 0)) = scaleS (kP Δ lam) (frOwn Δ cs (cs.N (blk bNode 0)))
      rw [s500]
      show cs.Nm (fb Δ 0 + 5) = scaleS (kP Δ lam) (cs.Nm (fb Δ 0 + 4))
      rw [hfb0, zero_add, zero_add, sNm5, sNm4]; simp [scaleS])
  have hctx : ctxOf Δ cs 0 = [] := by simp [ctxOf]
  have hfv : frV Δ cs 0 = c.Lm 0 := by simp only [frV, hfb0]; rw [sLm]
  rw [s500] at hV hU hR hS hcost
  rw [hctx, hfv] at hU hR hS
  rw [hfv] at hV
  have hRF := rt_RF_of_node Δ lam I ⟨c.Lm 0, hv⟩ hs hI hv0 cn hV hU hR hS
  have nLab := LabOK_DExec hO hDn sLab
  have hsub : ∀ b ∈ bsNode, b ∈ bsRoot := by decide
  have kN : ∀ j, j / 100 ∉ bsRoot → j / 100 ∉ bsNode := fun j hj e => hj (hsub _ e)
  have hfa := rt_fold_frame (O := I.oracle) (ω := fun _ => false) (ξ := noExt) rAfterNode
    (by decide) cn
  have aN : ∀ j, j / 100 ∉ bsRoot →
      (rAfterNode.foldl (exec I.oracle (fun _ => false) noExt) cn).N j = cn.N j := by
    intro j hj
    refine hfa.1 j ?_
    intro i hi hri
    simp [rAfterNode] at hi
    rcases hi with h | h | h <;> subst h <;> simp [wN] at hri <;> subst hri <;> exact hj (by decide)
  have aA : ∀ j, j / 100 ∉ bsRoot →
      (rAfterNode.foldl (exec I.oracle (fun _ => false) noExt) cn).A j = cn.A j := by
    intro j hj
    refine hfa.2.2.1 j ?_
    intro i hi hri
    simp [rAfterNode] at hi
    rcases hi with h | h | h <;> subst h <;> simp [wA] at hri <;> subst hri <;> exact hj (by decide)
  have aL : ∀ j, (rAfterNode.foldl (exec I.oracle (fun _ => false) noExt) cn).L j = cn.L j := by
    intro j
    refine hfa.2.1 j ?_
    intro i hi hri
    simp [rAfterNode] at hi
    rcases hi with h | h | h <;> subst h <;> simp [wL] at hri
  have a1004 : (rAfterNode.foldl (exec I.oracle (fun _ => false) noExt) cn).N 1004 =
      (rtOns I ⟨c.Lm 0, hv⟩).length := by
    rw [← hRF.2.1]
    simp [rAfterNode, exec, Config.next, Config.charge, Function.update_apply]
  have a1005 : (rAfterNode.foldl (exec I.oracle (fun _ => false) noExt) cn).N 1005 = 0 := by
    simp [rAfterNode, exec, Config.next, Config.charge, Function.update_apply]
  have aD : DCost cn (rAfterNode.foldl (exec I.oracle (fun _ => false) noExt) cn)
      (3 * Ch (Vr Δ lam)) (3 * (Ch (Vr Δ lam) + lb)) := by
    refine rt_fold_cost' (Vr Δ lam) lb I.oracle rAfterNode cn ?_
    have h0 := hRF.2.1
    simp [OpsAll, rAfterNode, OpsLe, exec, Config.next, Config.charge, Function.update_apply, h0]
    unfold Vr
    omega
  refine ⟨cs, cn, rAfterNode.foldl (exec I.oracle (fun _ => false) noExt) cn,
    hcs ▸ rt_dexec_insSeq rSetup (rt_noflip rSetup (by decide)) c, sD, hDn,
    by simpa using hcost, rt_dexec_insSeq rAfterNode (rt_noflip rAfterNode (by decide)) cn, aD,
    ⟨fun j hj => ?_, fun j hj => ?_, ?_, rt_lab_fold hO rAfterNode cn nLab, ?_, a1004,
      by rw [a1005]; omega, Or.inl a1005⟩, a1005⟩
  · rw [aN j hj, hRFn.1 j (kN j hj) (by simp), sN j hj]
  · rw [aL j, aA j hj, (hRFn.2.1 j (kN j hj)).1, (hRFn.2.1 j (kN j hj)).2]
    exact sLA j hj
  · rw [hfa.2.2.2.1, hRFn.2.2, sres]
  · unfold RF at hRF ⊢
    rw [hfa.2.2.2.2.1, hfa.2.2.2.2.2.2 (by decide)]
    exact hRF

theorem r_law (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (lb : ℕ)
    (hs : Standing Δ lam) (hI : ValidInput I Δ) (hO : OracleOK I.oracle Δ lb)
    {node bern fac : Stmt} {C : ℕ → ℕ} {Kf Kn : ℕ} (hB : BernOK bern C)
    (hF : FacOK Δ lam fac Kf) (hN : NodeOK Δ lam node Kn) (c : Config) (hv : c.Lm 0 ∈ I.vertices)
    (hL : LabOK lb c) (hP : ParamsOK Δ lam c)
    (hpin : (⟨c.Lm 0, hv⟩ : I.vertices) ∉ I.pinDeleted)
    (f : Config → ENNReal) (hf : Insens bsRoot [1001] 0 f) :
    Ep I.oracle noExt (rootCode node bern fac) f c ≤
      VV (deletionOdds I.graph (lam : ℝ) I.pinDeleted ⟨c.Lm 0, hv⟩) (f (setN c 1001 1))
        (f (setN c 1001 0)) := by
  have hv0 : (⟨c.Lm 0, hv⟩ : I.vertices) ∉ ctxD I [] := by rw [ctxD_nil]; exact hpin
  obtain ⟨cs, cn, ca, hDs, -, hDn, -, hDa, -, hRI, h5⟩ := r_pre Δ lam I lb hs hI hO hN c hv hL hP hv0
  have hrec := rt_rec Δ lam I ⟨c.Lm 0, hv⟩ hs hI hv0
  rw [ctxD_nil, ← rt_Qt_zero] at hrec
  have hQ0 := (rt_Qt_bounds Δ lam I ⟨c.Lm 0, hv⟩ hs hI hv0 0).1
  have hα := rt_alpha_pos Δ lam hs
  have hαr : (lam.num.toNat : ℝ) ≠ 0 := by exact_mod_cast hα.ne'
  have hβr : (lam.den : ℝ) ≠ 0 := by exact_mod_cast lam.den_pos.ne'
  have hlam : ((lam : ℚ) : ℝ) = (lam.num.toNat : ℝ) / (lam.den : ℝ) := by
    conv_lhs => rw [← GL_lam lam hs.2.1]
    push_cast; ring
  have hR0 : 0 ≤ deletionOdds I.graph (lam : ℝ) I.pinDeleted ⟨c.Lm 0, hv⟩ := by
    rw [hrec]; exact mul_nonneg (by exact_mod_cast hs.2.1.le) hQ0
  have hQ : Qt lam I ⟨c.Lm 0, hv⟩ 0 =
      deletionOdds I.graph (lam : ℝ) I.pinDeleted ⟨c.Lm 0, hv⟩ * lam.den / lam.num.toNat := by
    rw [hrec, hlam]; field_simp
  unfold rootCode
  rw [Ep_dexec_seq hDs, Ep_dexec_seq hDn, Ep_dexec_seq hDa]
  refine (r_outer_law Δ lam I ⟨c.Lm 0, hv⟩ lb hs hI hO hv0 hB hF hf hP _ hR0 hQ ca).trans
    (le_of_eq ?_)
  unfold Xout; rw [if_pos h5, if_pos hRI]

theorem r_ibody_done (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (v0 : I.vertices) (lb : ℕ)
    (hs : Standing Δ lam) (hI : ValidInput I Δ) (hO : OracleOK I.oracle Δ lb)
    (hv0 : v0 ∉ ctxD I []) {bern fac : Stmt} {C : ℕ → ℕ} {Kf : ℕ} (hB : BernOK bern C)
    (hF : FacOK Δ lam fac Kf) {c : Config} (hP : ParamsOK Δ lam c)
    (y : Config) (h : RJ Δ lam I v0 lb c y) (hi : y.N 1006 < (rtOns I v0).length) (m : ℕ) :
    AllDone (fun z => RJ Δ lam I v0 lb c z ∧ y.N 1006 + 1 ≤ z.N 1006)
      (sem I.oracle noExt (rIBody bern fac) m y) := by
  obtain ⟨hRJ, e6, hQH, -⟩ := rt_cur Δ lam I v0 lb hI hO hP h hi
  unfold rIBody
  refine AllDone_seq (fun x => x = rCur.foldl (exec I.oracle (fun _ => false) noExt) y) _ _ _ m y
    (AllDone_of_DExec (rt_dexec_insSeq rCur (rt_noflip rCur (by decide)) y) m) ?_
  intro x hx
  rw [hx]
  refine AllDone_seq _ _ _ _ m _ (q_done Δ lam I v0 lb hs hI hO hv0 hB hF _ _ hQH m) ?_
  intro w hw
  obtain ⟨hRJw, e6w⟩ := rt_RJ_q hI hRJ hw
  have e4 : (Cond.after (.njz 901) w).N 1004 = (rtOns I v0).length := hRJw.1.2.2.2.2.2.1
  have e6' : (Cond.after (.njz 901) w).N 1006 = y.N 1006 := e6w.trans e6
  refine AllDone_ite _ _ _ _ m w (fun _ => ?_) (fun _ => ?_)
  · obtain ⟨hz, hz6⟩ := rt_RJ_add6 (w := Cond.after (.njz 901) w) hO hP hRJw 1004 (by omega)
    refine AllDone_imp (AllDone_of_DExec (rt_dexec_insSeq _ (rt_noflip _ (by decide)) _) m) ?_
    intro z hz'
    rw [hz']
    exact ⟨hz, by rw [hz6]; omega⟩
  · obtain ⟨hz, hz6⟩ := rt_RJ_add6 (w := Cond.after (.njz 901) w) hO hP hRJw 1006 (by omega)
    refine AllDone_imp (AllDone_of_DExec (rt_dexec_insSeq _ (rt_noflip _ (by decide)) _) m) ?_
    intro z hz'
    rw [hz']
    exact ⟨hz, show _ ≤ ([Instr.add 1006 1006 rONE].foldl (exec I.oracle (fun _ => false) noExt)
      (Cond.after (.njz 901) w)).N 1006 by rw [hz6]; omega⟩

theorem r_inner_done (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (v0 : I.vertices) (lb : ℕ)
    (hs : Standing Δ lam) (hI : ValidInput I Δ) (hO : OracleOK I.oracle Δ lb)
    (hv0 : v0 ∉ ctxD I []) {bern fac : Stmt} {C : ℕ → ℕ} {Kf : ℕ} (hB : BernOK bern C)
    (hF : FacOK Δ lam fac Kf) {c : Config} (hP : ParamsOK Δ lam c) (m : ℕ)
    (y : Config) (h : RJ Δ lam I v0 lb c y) :
    AllDone (fun z => RJ Δ lam I v0 lb c z ∧ ¬ z.N 1006 < z.N 1004)
      (sem I.oracle noExt (rInner bern fac) m y) :=
  AllDone_loop (RJ Δ lam I v0 lb c) _ (.njlt 1006 1004) (rIBody bern fac)
    (fun y hy hc m => AllDone_imp (r_ibody_done Δ lam I v0 lb hs hI hO hv0 hB hF hP
      (Cond.after (.njlt 1006 1004) y) hy (by
        have h4 := hy.1.2.2.2.2.2.1
        have : y.N 1006 < y.N 1004 := by simpa [Cond.holds] using hc
        show y.N 1006 < _; omega) m) (fun z hz => hz.1))
    (fun y hy hc => ⟨hy, show ¬ y.N 1006 < y.N 1004 by simpa [Cond.holds] using hc⟩) m y h

theorem r_after_done (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (v0 : I.vertices) (lb : ℕ)
    {c : Config} (m : ℕ) (z : Config) (h : RJ Δ lam I v0 lb c z) :
    AllDone (RI Δ lam I v0 lb c) (sem I.oracle noExt rAfter m z) := by
  unfold rAfter
  refine AllDone_ite _ _ _ _ m z (fun _ => AllDone_skip _ m _ h.1) (fun _ => ?_)
  refine AllDone_imp (AllDone_of_DExec (rt_dexec_insSeq _ (rt_noflip _ (by decide)) _) m) ?_
  intro w hw
  rw [hw]
  exact (rt_RI_set (y := Cond.after (.njlt 1004 1006) z) h.1 0 (by norm_num)).1

theorem r_body_done (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (v0 : I.vertices) (lb : ℕ)
    (hs : Standing Δ lam) (hI : ValidInput I Δ) (hO : OracleOK I.oracle Δ lb)
    (hv0 : v0 ∉ ctxD I []) {bern fac : Stmt} {C : ℕ → ℕ} {Kf : ℕ} (hB : BernOK bern C)
    (hF : FacOK Δ lam fac Kf) {c : Config} (hP : ParamsOK Δ lam c)
    (y : Config) (h : RI Δ lam I v0 lb c y) (h5 : y.N 1005 = 0) (m : ℕ) :
    AllDone (RI Δ lam I v0 lb c) (sem I.oracle noExt (rBody bern fac) m y) := by
  have hPy := rt_RI_params hP h
  have hA : y.N 2 = lam.num.toNat := hPy.2.2.2.1
  have hBd : y.N 3 = lam.den := hPy.2.2.2.2.1
  have hβ : 0 < lam.den := lam.den_pos
  have hQ1 := rt_RI_fold (c := c) hO [Instr.ncopy 400 rB, .add 401 rA rB] (by decide) (by decide)
    (by decide) (by decide) (by decide) h
  have v400 : ([Instr.ncopy 400 rB, .add 401 rA rB].foldl
      (exec I.oracle (fun _ => false) noExt) y).N 400 = lam.den := by
    simp [exec, Config.next, Config.charge, Function.update_apply, hBd]
  have v401 : ([Instr.ncopy 400 rB, .add 401 rA rB].foldl
      (exec I.oracle (fun _ => false) noExt) y).N 401 = lam.num.toNat + lam.den := by
    simp [exec, Config.next, Config.charge, Function.update_apply, hBd, hA]
  have v1005 : ([Instr.ncopy 400 rB, .add 401 rA rB].foldl
      (exec I.oracle (fun _ => false) noExt) y).N 1005 = 0 := by
    simp [exec, Config.next, Config.charge, Function.update_apply, h5]
  unfold rBody
  refine AllDone_seq (fun x => x = [Instr.ncopy 400 rB, .add 401 rA rB].foldl
    (exec I.oracle (fun _ => false) noExt) y) _ _ _ m y
    (AllDone_of_DExec (rt_dexec_insSeq _ (rt_noflip _ (by decide)) y) m) ?_
  intro y1 hy1
  rw [← hy1] at hQ1 v400 v401 v1005
  obtain ⟨hall, -, -⟩ := hB I.oracle y1 (by show y1.N 400 ≤ y1.N 401; rw [v400, v401]; omega)
    (by show 0 < y1.N 401; rw [v401]; omega)
  refine AllDone_seq _ _ _ _ m _ (AllDone_and (hall m) (rt_lab_alldone hO bern m _ hQ1.2.2.2.1)) ?_
  rintro c' ⟨⟨hR', hM, -⟩, hl⟩
  have hQ' := rt_RI_bern hQ1 hR' hM hl
  have h1005 : c'.N 1005 = 0 := by rw [hR'.1 1005 (by decide) (by simp), v1005]
  refine AllDone_ite _ _ _ _ m c' (fun _ => ?_) (fun _ => ?_)
  · have hRI2 := rt_RI_fold (c := c) hO [Instr.nconst 1006 0] (by decide) (by decide)
      (by decide) (by decide) (by decide) (y := Cond.after (.njz 402) c') hQ'
    have v6 : ([Instr.nconst 1006 0].foldl (exec I.oracle (fun _ => false) noExt)
        (Cond.after (.njz 402) c')).N 1006 = 0 := by
      simp [exec, Config.next, Config.charge]
    have v5 : ([Instr.nconst 1006 0].foldl (exec I.oracle (fun _ => false) noExt)
        (Cond.after (.njz 402) c')).N 1005 = 0 := by
      simp [exec, Config.next, Config.charge, Function.update_apply]; exact h1005
    have hRJ2 : RJ Δ lam I v0 lb c ([Instr.nconst 1006 0].foldl
        (exec I.oracle (fun _ => false) noExt) (Cond.after (.njz 402) c')) :=
      ⟨hRI2, v5, by rw [v6]; omega⟩
    refine AllDone_seq (fun x => x = [Instr.nconst 1006 0].foldl
      (exec I.oracle (fun _ => false) noExt) (Cond.after (.njz 402) c')) _ _ _ m _
      (AllDone_of_DExec (rt_dexec_insSeq _ (rt_noflip _ (by decide)) _) m) ?_
    intro y2 hy2
    rw [hy2]
    refine AllDone_seq _ _ _ _ m _
      (r_inner_done Δ lam I v0 lb hs hI hO hv0 hB hF hP m _ hRJ2) ?_
    rintro z ⟨hz, -⟩
    exact r_after_done Δ lam I v0 lb m z hz
  · refine AllDone_imp (AllDone_of_DExec (rt_dexec_insSeq _ (rt_noflip _ (by decide)) _) m) ?_
    intro w hw
    rw [hw]
    exact (rt_RI_set (y := Cond.after (.njz 402) c') hQ' 1 le_rfl).1

theorem r_outer_done (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (v0 : I.vertices) (lb : ℕ)
    (hs : Standing Δ lam) (hI : ValidInput I Δ) (hO : OracleOK I.oracle Δ lb)
    (hv0 : v0 ∉ ctxD I []) {bern fac : Stmt} {C : ℕ → ℕ} {Kf : ℕ} (hB : BernOK bern C)
    (hF : FacOK Δ lam fac Kf) {c : Config} (hP : ParamsOK Δ lam c) (n : ℕ)
    (y : Config) (h : RI Δ lam I v0 lb c y) :
    AllDone (fun w => RegFrame bsRoot [] c w ∧ w.N 1001 ≤ 1)
      (sem I.oracle noExt (.loop (.njz 1005) (rBody bern fac)) n y) :=
  AllDone_loop (RI Δ lam I v0 lb c) _ (.njz 1005) (rBody bern fac)
    (fun y hy hc m => AllDone_imp (r_body_done Δ lam I v0 lb hs hI hO hv0 hB hF hP
      (Cond.after (.njz 1005) y) hy (show y.N 1005 = 0 by simpa [Cond.holds] using hc) m)
      (fun z hz => hz))
    (fun y hy hc => by
      have h5 : y.N 1005 ≠ 0 := by simpa [Cond.holds] using hc
      refine ⟨⟨fun i hi _ => hy.1 i hi, fun i hi => hy.2.1 i hi, hy.2.2.1⟩, ?_⟩
      rcases hy.2.2.2.2.2.2.2 with h0 | h1
      · exact absurd h0 h5
      · exact h1) n y h

theorem rt_cb_dexec {O : Oracle} {s t : Stmt} {c c' : Config} (h : DExec O noExt s c c')
    {Kw Kb : ℕ} (hd : DCost c c' Kw Kb) {Kt Kt' : ℕ} (ht : CostBound O t c' Kt Kt') :
    CostBound O (.seq s t) c (Kw + Kt) (Kb + Kt') :=
  CostBound_seq (P := fun x => x = c') s t c Kw Kt Kb Kt' (fun n => AllDone_of_DExec h n)
    (CostBound_of_DExec h hd) (fun x hx => by rw [hx]; exact ht)

theorem rt_sz_self (n : ℕ) : sz n ≤ n := Nat.size_le.2 Nat.lt_two_pow_self

theorem rt_loop_cost {O : Oracle} {r : ℕ} {S : Stmt} {Inv : Config → Prop} (cst : Config → ℕ)
    (hjmp : ∀ y, cst (jmpC y) = cst y + 1)
    (haft : ∀ y, Inv y → cst (Cond.after (.njz r) y) ≤ cst y + 2)
    (hInvj : ∀ y, Inv y → Inv (jmpC y)) (K M : ℕ) (p : ENNReal)
    (hdone : ∀ y, Inv y → y.N r = 0 → ∀ m,
      AllDone Inv (sem O noExt S m (Cond.after (.njz r) y)))
    (hcost : ∀ y, Inv y → y.N r = 0 → ∀ m,
      E O noExt S m (fun x => (cst x : ENNReal)) (fun x => (cst x : ENNReal))
        (Cond.after (.njz r) y) ≤ ((cst (Cond.after (.njz r) y) + K : ℕ) : ENNReal))
    (hprob : ∀ y, Inv y → y.N r = 0 →
      Ep O noExt S (fun c => ((if c.N r = 0 then M else 0 : ℕ) : ENNReal))
        (Cond.after (.njz r) y) ≤ p * (M : ENNReal))
    (hratio : p * (M : ENNReal) + ((K + 6 : ℕ) : ENNReal) ≤ (M : ENNReal))
    (c1 : Config) (h0 : Inv c1) (h015 : c1.N r = 0) (n : ℕ) :
    E O noExt (.loop (.njz r) S) n (fun x => (cst x : ENNReal)) (fun x => (cst x : ENNReal)) c1 ≤
      ((cst c1 + M : ℕ) : ENNReal) := by
  classical
  let X : Config → ENNReal := fun y =>
    if Inv y then ((cst y + (if y.N r = 0 then M else 3) : ℕ) : ENNReal) else ⊤
  have hg : ∀ y, (cst y : ENNReal) ≤ X y := by
    intro y
    by_cases hQ : Inv y
    · simp only [X, if_pos hQ]; exact Nat.cast_le.2 (Nat.le_add_right _ _)
    · simp only [X, if_neg hQ]; exact le_top
  have hexit : ∀ y, (Cond.njz r).holds y = false →
      (cst (jmpC (Cond.after (.njz r) y)) : ENNReal) ≤ X y := by
    intro y hy
    have hy15 : y.N r ≠ 0 := by simpa [Cond.holds] using hy
    by_cases hQ : Inv y
    · simp only [X, if_pos hQ, if_neg hy15]
      have h1 := haft y hQ
      rw [hjmp]
      exact Nat.cast_le.2 (by omega)
    · simp only [X, if_neg hQ]; exact le_top
  have hbody : ∀ y, (Cond.njz r).holds y = true → ∀ m,
      E O noExt S m (fun c' => X (jmpC c')) (fun x => (cst x : ENNReal))
        (Cond.after (.njz r) y) ≤ X y := by
    intro y hy m
    have hy15 : y.N r = 0 := by simpa [Cond.holds] using hy
    by_cases hQ : Inv y
    · have hXy : X y = ((cst y + M : ℕ) : ENNReal) := by simp only [X, if_pos hQ, if_pos hy15]
      rw [hXy]
      have ha := haft y hQ
      calc E O noExt S m (fun c' => X (jmpC c')) (fun x => (cst x : ENNReal))
            (Cond.after (.njz r) y)
          ≤ E O noExt S m (fun c' => (cst c' : ENNReal) + (((4 : ℕ) : ENNReal) +
              ((if c'.N r = 0 then M else 0 : ℕ) : ENNReal))) (fun x => (cst x : ENNReal))
              (Cond.after (.njz r) y) := by
            refine E_mono_all _ _ _ (hdone y hQ hy15 m) (fun c' hc' => ?_) (fun _ => le_rfl)
            have e15 : (jmpC c').N r = c'.N r := rfl
            simp only [X, if_pos (hInvj c' hc'), hjmp, e15]
            rw [← Nat.cast_add, ← Nat.cast_add]
            exact Nat.cast_le.2 (by split_ifs <;> omega)
        _ ≤ E O noExt S m (fun x => (cst x : ENNReal)) (fun x => (cst x : ENNReal))
              (Cond.after (.njz r) y) + ((4 : ℕ) : ENNReal) +
            Ep O noExt S (fun c => ((if c.N r = 0 then M else 0 : ℕ) : ENNReal))
              (Cond.after (.njz r) y) := rt_E_split _ _ _ cst _ _
        _ ≤ ((cst (Cond.after (.njz r) y) + K : ℕ) : ENNReal) + ((4 : ℕ) : ENNReal) +
            p * (M : ENNReal) := by
            gcongr
            · exact hcost y hQ hy15 m
            · exact hprob y hQ hy15
        _ ≤ (cst y : ENNReal) + (p * (M : ENNReal) + ((K + 6 : ℕ) : ENNReal)) := by
            have : ((cst (Cond.after (.njz r) y) + K : ℕ) : ENNReal) + ((4 : ℕ) : ENNReal) ≤
                (cst y : ENNReal) + ((K + 6 : ℕ) : ENNReal) := by
              rw [← Nat.cast_add, ← Nat.cast_add]; exact Nat.cast_le.2 (by omega)
            calc _ ≤ (cst y : ENNReal) + ((K + 6 : ℕ) : ENNReal) + p * (M : ENNReal) :=
                  add_le_add this le_rfl
              _ = _ := by ring
        _ ≤ (cst y : ENNReal) + (M : ENNReal) := add_le_add le_rfl hratio
        _ = ((cst y + M : ℕ) : ENNReal) := by push_cast; ring
    · have hXy : X y = ⊤ := by simp only [X, if_neg hQ]
      rw [hXy]; exact le_top
  calc _ ≤ X c1 := E_loop_park (O := O) (ξ := noExt) (.njz r) S
        (fun x => (cst x : ENNReal)) (fun x => (cst x : ENNReal)) X hg hbody hexit n c1
    _ = _ := by simp only [X, if_pos h0, if_pos h015]

def rKiw (Δ : ℕ) (lam : ℚ) (C : ℕ → ℕ) (Kf : ℕ) : ℕ :=
  5 * Ch (Vr Δ lam) + (qCw Δ lam C Kf + (2 + 1 + 1 * Ch (Vr Δ lam)))
def rKib (Δ : ℕ) (lam : ℚ) (C : ℕ → ℕ) (Kf lb : ℕ) : ℕ :=
  5 * (Ch (Vr Δ lam) + lb) + (qCb Δ lam C Kf lb + (2 + 1 + 1 * (Ch (Vr Δ lam) + lb)))
def rKafw (Δ : ℕ) (lam : ℚ) : ℕ := 2 * Δ + 2 + 1 + 2 * Ch (Vr Δ lam)
def rKafb (Δ : ℕ) (lam : ℚ) (lb : ℕ) : ℕ := 2 * Δ + 2 + 1 + 2 * (Ch (Vr Δ lam) + lb)
def rKinw (Δ : ℕ) (lam : ℚ) (C : ℕ → ℕ) (Kf : ℕ) : ℕ :=
  (Δ + 1) * (rKiw Δ lam C Kf + 2 * Δ + 3) + (2 * Δ + 3)
def rKinb (Δ : ℕ) (lam : ℚ) (C : ℕ → ℕ) (Kf lb : ℕ) : ℕ :=
  (Δ + 1) * (rKib Δ lam C Kf lb + 2 * Δ + 3) + (2 * Δ + 3)
def rKbw (Δ : ℕ) (lam : ℚ) (C : ℕ → ℕ) (Kf : ℕ) : ℕ :=
  2 * Ch (Vr Δ lam) + (C (lam.num.toNat + lam.den) +
    (2 + 1 + (1 * Ch (Vr Δ lam) + (rKinw Δ lam C Kf + rKafw Δ lam))))
def rKbb (Δ : ℕ) (lam : ℚ) (C : ℕ → ℕ) (Kf lb : ℕ) : ℕ :=
  2 * (Ch (Vr Δ lam) + lb) + (C (lam.num.toNat + lam.den) +
    (2 + 1 + (1 * (Ch (Vr Δ lam) + lb) + (rKinb Δ lam C Kf lb + rKafb Δ lam lb))))
def rMw (Δ : ℕ) (lam : ℚ) (C : ℕ → ℕ) (Kf : ℕ) : ℕ :=
  (rKbw Δ lam C Kf + 6) * (1 + 2 * lam.num.toNat)
def rMb (Δ : ℕ) (lam : ℚ) (C : ℕ → ℕ) (Kf lb : ℕ) : ℕ :=
  (rKbb Δ lam C Kf lb + 6) * (1 + 2 * lam.num.toNat)
def rTw (Δ : ℕ) (lam : ℚ) (C : ℕ → ℕ) (Kf Kn : ℕ) : ℕ :=
  7 * Ch (Vr Δ lam) + (Kn + (3 * Ch (Vr Δ lam) + rMw Δ lam C Kf))
def rTb (Δ : ℕ) (lam : ℚ) (C : ℕ → ℕ) (Kf Kn lb : ℕ) : ℕ :=
  7 * (Ch (Vr Δ lam) + lb) + (Kn * (lb + 1) + (3 * (Ch (Vr Δ lam) + lb) + rMb Δ lam C Kf lb))

theorem r_ibody_cost (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (v0 : I.vertices) (lb : ℕ)
    (hs : Standing Δ lam) (hI : ValidInput I Δ) (hO : OracleOK I.oracle Δ lb)
    (hv0 : v0 ∉ ctxD I []) {bern fac : Stmt} {C : ℕ → ℕ} {Kf : ℕ} (hB : BernOK bern C)
    (hCm : Monotone C) (hF : FacOK Δ lam fac Kf) {c : Config} (hP : ParamsOK Δ lam c)
    (y : Config) (h : RJ Δ lam I v0 lb c y) (hi : y.N 1006 < (rtOns I v0).length) :
    CostBound I.oracle (rIBody bern fac) y (rKiw Δ lam C Kf) (rKib Δ lam C Kf lb) := by
  obtain ⟨hRJ, -, hQH, hD⟩ := rt_cur Δ lam I v0 lb hI hO hP h hi
  have hlen := rt_d_le Δ I v0 hI
  unfold rIBody rKiw rKib
  refine rt_cb_ins rCur (by decide) y hD _ ?_
  refine CostBound_seq (P := fun w => RegFrame bsQ [] (rCur.foldl
      (exec I.oracle (fun _ => false) noExt) y) w ∧ MemBelow (fb Δ 1) (rCur.foldl
      (exec I.oracle (fun _ => false) noExt) y) w ∧ w.N 901 ≤ 1 ∧ LabOK lb w) _ _ _ _ _ _ _
    (q_done Δ lam I v0 lb hs hI hO hv0 hB hF _ _ hQH)
    (q_cost Δ lam I v0 lb hs hI hO hv0 hB hCm hF _ _ hQH) ?_
  intro w hw
  obtain ⟨hRJw, -⟩ := rt_RJ_q hI hRJ hw
  have hONE : w.N 14 = 1 := (rt_RI_params hP hRJw.1).2.1
  have h4 : w.N 1004 = (rtOns I v0).length := hRJw.1.2.2.2.2.2.1
  have h6 : w.N 1006 ≤ (rtOns I v0).length + 1 := hRJw.2.2
  have hs1 := rt_sz1 hw.2.2.1
  refine rt_cb_ite (.njz 901) _ _ w _ _ 2 2 (by show 1 + sz (w.N 901) ≤ 2; omega)
    (by show 1 + sz (w.N 901) ≤ 2; omega) (fun _ => ?_) (fun _ => ?_)
  · refine rt_cb_insSeq _ (by decide) _ (rt_fold_cost' (Vr Δ lam) lb I.oracle _ _ ?_)
    simp only [OpsAll, OpsLe, and_true]
    show w.N 1004 + w.N 14 ≤ Vr Δ lam
    rw [h4, hONE]; unfold Vr; omega
  · refine rt_cb_insSeq _ (by decide) _ (rt_fold_cost' (Vr Δ lam) lb I.oracle _ _ ?_)
    simp only [OpsAll, OpsLe, and_true]
    show w.N 1006 + w.N 14 ≤ Vr Δ lam
    rw [hONE]; unfold Vr; omega

theorem r_after_cost (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (v0 : I.vertices) (lb : ℕ)
    (hI : ValidInput I Δ) {c : Config} (z : Config) (h : RJ Δ lam I v0 lb c z) :
    CostBound I.oracle rAfter z (rKafw Δ lam) (rKafb Δ lam lb) := by
  have hlen := rt_d_le Δ I v0 hI
  have h4 : z.N 1004 = (rtOns I v0).length := h.1.2.2.2.2.2.1
  have h6 := h.2.2
  have a1 := rt_sz_self (z.N 1004)
  have a2 := rt_sz_self (z.N 1006)
  unfold rAfter rKafw rKafb
  refine rt_cb_ite (.njlt 1004 1006) _ _ z _ _ (2 * Δ + 2) (2 * Δ + 2)
    (by show 1 + sz (z.N 1004) + sz (z.N 1006) ≤ 2 * Δ + 2; omega)
    (by show 1 + sz (z.N 1004) + sz (z.N 1006) ≤ 2 * Δ + 2; omega)
    (fun _ => rt_cb_mono (rt_cb_skip _) (Nat.zero_le _) (Nat.zero_le _)) (fun _ => ?_)
  refine rt_cb_insSeq _ (by decide) _ (rt_fold_cost' (Vr Δ lam) lb I.oracle _ _ ?_)
  simp [OpsAll, OpsLe, exec, Config.next, Config.charge]
  unfold Vr; omega

theorem r_inner_cost (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (v0 : I.vertices) (lb : ℕ)
    (hs : Standing Δ lam) (hI : ValidInput I Δ) (hO : OracleOK I.oracle Δ lb)
    (hv0 : v0 ∉ ctxD I []) {bern fac : Stmt} {C : ℕ → ℕ} {Kf : ℕ} (hB : BernOK bern C)
    (hF : FacOK Δ lam fac Kf) {c : Config} (hP : ParamsOK Δ lam c) (cst : Config → ℕ)
    (hjmp : ∀ y, cst (jmpC y) = cst y + 1)
    (haft : ∀ y, RJ Δ lam I v0 lb c y →
      cst (Cond.after (.njlt 1006 1004) y) ≤ cst y + (2 * Δ + 2))
    (K : ℕ) (hcost : ∀ y, RJ Δ lam I v0 lb c y → y.N 1006 < (rtOns I v0).length → ∀ m,
      E I.oracle noExt (rIBody bern fac) m (fun x => (cst x : ENNReal))
        (fun x => (cst x : ENNReal)) y ≤ ((cst y + K : ℕ) : ENNReal))
    (n : ℕ) (y : Config) (h : RJ Δ lam I v0 lb c y) :
    E I.oracle noExt (rInner bern fac) n (fun x => (cst x : ENNReal)) (fun x => (cst x : ENNReal)) y
      ≤ ((cst y + ((rtOns I v0).length + 1 - y.N 1006) * (K + 2 * Δ + 3) + (2 * Δ + 3) : ℕ) :
        ENNReal) := by
  classical
  have hlen := rt_d_le Δ I v0 hI
  let X : Config → ENNReal := fun y => if RJ Δ lam I v0 lb c y then
    ((cst y + ((rtOns I v0).length + 1 - y.N 1006) * (K + 2 * Δ + 3) + (2 * Δ + 3) : ℕ) :
      ENNReal) else ⊤
  have hg : ∀ y, (cst y : ENNReal) ≤ X y := by
    intro y
    by_cases hR : RJ Δ lam I v0 lb c y
    · simp only [X, if_pos hR]; exact Nat.cast_le.2 (by omega)
    · simp only [X, if_neg hR]; exact le_top
  have hexit : ∀ y, (Cond.njlt 1006 1004).holds y = false →
      (cst (jmpC (Cond.after (.njlt 1006 1004) y)) : ENNReal) ≤ X y := by
    intro y _
    by_cases hR : RJ Δ lam I v0 lb c y
    · simp only [X, if_pos hR]
      have := haft y hR
      rw [hjmp]
      exact Nat.cast_le.2 (by omega)
    · simp only [X, if_neg hR]; exact le_top
  have hbody : ∀ y, (Cond.njlt 1006 1004).holds y = true → ∀ m,
      E I.oracle noExt (rIBody bern fac) m (fun c' => X (jmpC c')) (fun x => (cst x : ENNReal))
        (Cond.after (.njlt 1006 1004) y) ≤ X y := by
    intro y hy m
    have hlt : y.N 1006 < y.N 1004 := by simpa [Cond.holds] using hy
    by_cases hR : RJ Δ lam I v0 lb c y
    · have h4 := hR.1.2.2.2.2.2.1
      have hi : y.N 1006 < (rtOns I v0).length := by omega
      simp only [X, if_pos hR]
      have key : ∀ z, RJ Δ lam I v0 lb c z ∧ y.N 1006 + 1 ≤ z.N 1006 →
          X (jmpC z) ≤ ((cst z + (1 + ((rtOns I v0).length - y.N 1006) * (K + 2 * Δ + 3) +
            (2 * Δ + 3)) : ℕ) : ENNReal) := by
        rintro z ⟨hz, hz6⟩
        simp only [X, if_pos (show RJ Δ lam I v0 lb c (jmpC z) from hz)]
        rw [hjmp]
        refine Nat.cast_le.2 ?_
        have e6 : (jmpC z).N 1006 = z.N 1006 := rfl
        rw [e6]
        have := Nat.mul_le_mul_right (K + 2 * Δ + 3)
          (show (rtOns I v0).length + 1 - z.N 1006 ≤ (rtOns I v0).length - y.N 1006 by omega)
        omega
      calc E I.oracle noExt (rIBody bern fac) m (fun c' => X (jmpC c'))
            (fun x => (cst x : ENNReal)) (Cond.after (.njlt 1006 1004) y)
          ≤ E I.oracle noExt (rIBody bern fac) m
            (fun x => ((cst x + (1 + ((rtOns I v0).length - y.N 1006) * (K + 2 * Δ + 3) +
              (2 * Δ + 3)) : ℕ) : ENNReal))
            (fun x => (cst x : ENNReal)) (Cond.after (.njlt 1006 1004) y) :=
            E_mono_all _ _ _ (r_ibody_done Δ lam I v0 lb hs hI hO hv0 hB hF hP
              (Cond.after (.njlt 1006 1004) y) hR hi m) key (fun _ => le_rfl)
        _ ≤ E I.oracle noExt (rIBody bern fac) m (fun x => (cst x : ENNReal))
              (fun x => (cst x : ENNReal)) (Cond.after (.njlt 1006 1004) y) +
            ((1 + ((rtOns I v0).length - y.N 1006) * (K + 2 * Δ + 3) + (2 * Δ + 3) : ℕ) :
              ENNReal) := rt_E_shift _ _ _ cst _
        _ ≤ ((cst (Cond.after (.njlt 1006 1004) y) + K : ℕ) : ENNReal) +
            ((1 + ((rtOns I v0).length - y.N 1006) * (K + 2 * Δ + 3) + (2 * Δ + 3) : ℕ) :
              ENNReal) :=
            add_le_add (hcost (Cond.after (.njlt 1006 1004) y) hR hi m) le_rfl
        _ ≤ _ := by
            rw [← Nat.cast_add]
            refine Nat.cast_le.2 ?_
            have ha := haft y hR
            have e : ((rtOns I v0).length + 1 - y.N 1006) * (K + 2 * Δ + 3) =
                ((rtOns I v0).length - y.N 1006) * (K + 2 * Δ + 3) + (K + 2 * Δ + 3) := by
              rw [show (rtOns I v0).length + 1 - y.N 1006 = ((rtOns I v0).length - y.N 1006) + 1
                by omega, add_mul, one_mul]
            rw [e]
            omega
    · simp only [X, if_neg hR]; exact le_top
  calc _ ≤ X y := E_loop_park (O := I.oracle) (ξ := noExt) (.njlt 1006 1004) (rIBody bern fac)
        (fun x => (cst x : ENNReal)) (fun x => (cst x : ENNReal)) X hg hbody hexit n y
    _ = _ := by simp only [X, if_pos h]

theorem r_inner_cb (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (v0 : I.vertices) (lb : ℕ)
    (hs : Standing Δ lam) (hI : ValidInput I Δ) (hO : OracleOK I.oracle Δ lb)
    (hv0 : v0 ∉ ctxD I []) {bern fac : Stmt} {C : ℕ → ℕ} {Kf : ℕ} (hB : BernOK bern C)
    (hCm : Monotone C) (hF : FacOK Δ lam fac Kf) {c : Config} (hP : ParamsOK Δ lam c)
    (y : Config) (h : RJ Δ lam I v0 lb c y) :
    CostBound I.oracle (rInner bern fac) y (rKinw Δ lam C Kf) (rKinb Δ lam C Kf lb) := by
  have hlen := rt_d_le Δ I v0 hI
  have haft : ∀ y, RJ Δ lam I v0 lb c y → sz (y.N 1006) + sz (y.N 1004) ≤ 2 * Δ + 1 := by
    intro y hy
    have a1 := rt_sz_self (y.N 1004)
    have a2 := rt_sz_self (y.N 1006)
    have h4 := hy.1.2.2.2.2.2.1
    have h6 := hy.2.2
    omega
  intro n
  constructor
  · refine (r_inner_cost Δ lam I v0 lb hs hI hO hv0 hB hF hP (fun x => x.word) (fun _ => rfl)
      (fun y hy => by
        have := haft y hy
        show y.word + (1 + sz (y.N 1006) + sz (y.N 1004)) ≤ y.word + (2 * Δ + 2); omega)
      (rKiw Δ lam C Kf)
      (fun y hy hi m => (r_ibody_cost Δ lam I v0 lb hs hI hO hv0 hB hCm hF hP y hy hi m).1)
      n y h).trans (Nat.cast_le.2 ?_)
    have := Nat.mul_le_mul_right (rKiw Δ lam C Kf + 2 * Δ + 3)
      (show (rtOns I v0).length + 1 - y.N 1006 ≤ Δ + 1 by omega)
    unfold rKinw; omega
  · refine (r_inner_cost Δ lam I v0 lb hs hI hO hv0 hB hF hP (fun x => x.bit) (fun _ => rfl)
      (fun y hy => by
        have := haft y hy
        show y.bit + (1 + sz (y.N 1006) + sz (y.N 1004)) ≤ y.bit + (2 * Δ + 2); omega)
      (rKib Δ lam C Kf lb)
      (fun y hy hi m => (r_ibody_cost Δ lam I v0 lb hs hI hO hv0 hB hCm hF hP y hy hi m).2)
      n y h).trans (Nat.cast_le.2 ?_)
    have := Nat.mul_le_mul_right (rKib Δ lam C Kf lb + 2 * Δ + 3)
      (show (rtOns I v0).length + 1 - y.N 1006 ≤ Δ + 1 by omega)
    unfold rKinb; omega

theorem r_body_cost (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (v0 : I.vertices) (lb : ℕ)
    (hs : Standing Δ lam) (hI : ValidInput I Δ) (hO : OracleOK I.oracle Δ lb)
    (hv0 : v0 ∉ ctxD I []) {bern fac : Stmt} {C : ℕ → ℕ} {Kf : ℕ} (hB : BernOK bern C)
    (hCm : Monotone C) (hF : FacOK Δ lam fac Kf) {c : Config} (hP : ParamsOK Δ lam c)
    (y : Config) (h : RI Δ lam I v0 lb c y) (h5 : y.N 1005 = 0) :
    CostBound I.oracle (rBody bern fac) y (rKbw Δ lam C Kf) (rKbb Δ lam C Kf lb) := by
  have hPy := rt_RI_params hP h
  have hA : y.N 2 = lam.num.toNat := hPy.2.2.2.1
  have hBd : y.N 3 = lam.den := hPy.2.2.2.2.1
  have hβ : 0 < lam.den := lam.den_pos
  have hlen := rt_d_le Δ I v0 hI
  have hQ1 := rt_RI_fold (c := c) hO [Instr.ncopy 400 rB, .add 401 rA rB] (by decide) (by decide)
    (by decide) (by decide) (by decide) h
  have v400 : ([Instr.ncopy 400 rB, .add 401 rA rB].foldl
      (exec I.oracle (fun _ => false) noExt) y).N 400 = lam.den := by
    simp [exec, Config.next, Config.charge, Function.update_apply, hBd]
  have v401 : ([Instr.ncopy 400 rB, .add 401 rA rB].foldl
      (exec I.oracle (fun _ => false) noExt) y).N 401 = lam.num.toNat + lam.den := by
    simp [exec, Config.next, Config.charge, Function.update_apply, hBd, hA]
  have v1005 : ([Instr.ncopy 400 rB, .add 401 rA rB].foldl
      (exec I.oracle (fun _ => false) noExt) y).N 1005 = 0 := by
    simp [exec, Config.next, Config.charge, Function.update_apply, h5]
  have hD : DCost y ([Instr.ncopy 400 rB, .add 401 rA rB].foldl
      (exec I.oracle (fun _ => false) noExt) y) (2 * Ch (Vr Δ lam)) (2 * (Ch (Vr Δ lam) + lb)) := by
    refine rt_fold_cost' (Vr Δ lam) lb I.oracle _ y ?_
    simp [OpsAll, OpsLe, exec, Config.next, Config.charge, Function.update_apply, hA, hBd]
    unfold Vr; omega
  unfold rBody rKbw rKbb
  refine rt_cb_ins _ (by decide) y hD _ ?_
  generalize [Instr.ncopy 400 rB, .add 401 rA rB].foldl (exec I.oracle (fun _ => false) noExt) y
    = y1 at hQ1 v400 v401 v1005
  obtain ⟨hall, -, hcb⟩ := hB I.oracle y1 (by show y1.N 400 ≤ y1.N 401; rw [v400, v401]; omega)
    (by show 0 < y1.N 401; rw [v401]; omega)
  rw [show y1.N (blk bBern 1) = lam.num.toNat + lam.den from v401] at hcb
  refine CostBound_seq (P := fun c' => (RegFrame [bBern] [] y1 c' ∧ MemEq y1 c' ∧
      c'.N (blk bBern 2) ≤ 1) ∧ LabOK lb c') _ _ _ _ _ _ _
    (fun n => AllDone_and (hall n) (rt_lab_alldone hO bern n _ hQ1.2.2.2.1)) hcb ?_
  rintro c' ⟨⟨hR', hM, hb⟩, hl⟩
  have hb' : c'.N 402 ≤ 1 := hb
  have hQ' := rt_RI_bern hQ1 hR' hM hl
  have h1005 : c'.N 1005 = 0 := by rw [hR'.1 1005 (by decide) (by simp), v1005]
  have hs1 := rt_sz1 hb'
  refine rt_cb_ite (.njz 402) _ _ c' _ _ 2 2 (by show 1 + sz (c'.N 402) ≤ 2; omega)
    (by show 1 + sz (c'.N 402) ≤ 2; omega) (fun _ => ?_) (fun _ => ?_)
  · have hRI2 := rt_RI_fold (c := c) hO [Instr.nconst 1006 0] (by decide) (by decide)
      (by decide) (by decide) (by decide) (y := Cond.after (.njz 402) c') hQ'
    have v6 : ([Instr.nconst 1006 0].foldl (exec I.oracle (fun _ => false) noExt)
        (Cond.after (.njz 402) c')).N 1006 = 0 := by
      simp [exec, Config.next, Config.charge]
    have v5 : ([Instr.nconst 1006 0].foldl (exec I.oracle (fun _ => false) noExt)
        (Cond.after (.njz 402) c')).N 1005 = 0 := by
      simp [exec, Config.next, Config.charge, Function.update_apply]; exact h1005
    have hRJ2 : RJ Δ lam I v0 lb c ([Instr.nconst 1006 0].foldl
        (exec I.oracle (fun _ => false) noExt) (Cond.after (.njz 402) c')) :=
      ⟨hRI2, v5, by rw [v6]; omega⟩
    refine rt_cb_ins [Instr.nconst 1006 0] (by decide) _
      (rt_fold_cost' (Vr Δ lam) lb I.oracle _ _ (by simp [OpsAll, OpsLe])) _ ?_
    exact CostBound_seq (P := fun z => RJ Δ lam I v0 lb c z ∧ ¬ z.N 1006 < z.N 1004) _ _ _ _ _
      _ _ (fun n => r_inner_done Δ lam I v0 lb hs hI hO hv0 hB hF hP n _ hRJ2)
      (r_inner_cb Δ lam I v0 lb hs hI hO hv0 hB hCm hF hP _ hRJ2)
      (fun z hz => r_after_cost Δ lam I v0 lb hI z hz.1)
  · refine rt_cb_mono (rt_cb_insSeq _ (by decide) _ (rt_fold_cost' (Vr Δ lam) lb I.oracle _ _
      (by simp [OpsAll, OpsLe, exec, Config.next, Config.charge]; unfold Vr; omega))) ?_ ?_
    · show 2 * Ch (Vr Δ lam) ≤ 1 * Ch (Vr Δ lam) + (rKinw Δ lam C Kf + rKafw Δ lam)
      unfold rKafw; omega
    · show 2 * (Ch (Vr Δ lam) + lb) ≤ 1 * (Ch (Vr Δ lam) + lb) +
        (rKinb Δ lam C Kf lb + rKafb Δ lam lb)
      unfold rKafb; omega

theorem r_prob (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (v0 : I.vertices) (lb : ℕ)
    (hO : OracleOK I.oracle Δ lb) {bern fac : Stmt} {C : ℕ → ℕ} (hB : BernOK bern C)
    {c : Config} (hP : ParamsOK Δ lam c) (M : ℕ) (y : Config) (h : RI Δ lam I v0 lb c y)
    (h5 : y.N 1005 = 0) :
    Ep I.oracle noExt (rBody bern fac) (fun c => ((if c.N 1005 = 0 then M else 0 : ℕ) : ENNReal))
      y ≤ ((lam.num.toNat + lam.den - lam.den : ℕ) : ENNReal) /
        ((lam.num.toNat + lam.den : ℕ) : ENNReal) * (M : ENNReal) := by
  have hPy := rt_RI_params hP h
  have hA : y.N 2 = lam.num.toNat := hPy.2.2.2.1
  have hBd : y.N 3 = lam.den := hPy.2.2.2.2.1
  have hβ : 0 < lam.den := lam.den_pos
  have hQ1 := rt_RI_fold (c := c) hO [Instr.ncopy 400 rB, .add 401 rA rB] (by decide) (by decide)
    (by decide) (by decide) (by decide) h
  have v400 : ([Instr.ncopy 400 rB, .add 401 rA rB].foldl
      (exec I.oracle (fun _ => false) noExt) y).N 400 = lam.den := by
    simp [exec, Config.next, Config.charge, Function.update_apply, hBd]
  have v401 : ([Instr.ncopy 400 rB, .add 401 rA rB].foldl
      (exec I.oracle (fun _ => false) noExt) y).N 401 = lam.num.toNat + lam.den := by
    simp [exec, Config.next, Config.charge, Function.update_apply, hBd, hA]
  unfold rBody
  rw [Ep_dexec_seq (rt_dexec_insSeq [Instr.ncopy 400 rB, .add 401 rA rB]
    (rt_noflip [Instr.ncopy 400 rB, .add 401 rA rB] (by decide)) y)]
  generalize [Instr.ncopy 400 rB, .add 401 rA rB].foldl (exec I.oracle (fun _ => false) noExt) y
    = y1 at hQ1 v400 v401
  have hz : ∀ z : Config, z.N 1005 = 1 →
      ((if (jmpC z).N 1005 = 0 then M else 0 : ℕ) : ENNReal) ≤ 0 := by
    intro z hz
    rw [show (jmpC z).N 1005 = 1 from hz]; simp
  refine (rt_bern_call hB hO hQ1.2.2.2.1 (by rw [v400, v401]; omega) (by rw [v401]; omega)
    (A1 := 0) (A0 := (M : ENNReal)) ?_).trans ?_
  · intro c' hR' hM hb hl
    have hQ' := rt_RI_bern hQ1 hR' hM hl
    rw [Ep_ite]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb with h0 | h1
    · have hh : (Cond.njz 402).holds c' = true := by simp [Cond.holds, h0]
      rw [if_pos hh, if_neg (by omega)]
      exact (Ep_mono (O := I.oracle) (ξ := noExt) _ (f' := fun _ => (M : ENNReal))
        (fun c => by split_ifs <;> simp) _).trans (rt_Ep_const_le _ _ _)
    · have hh : (Cond.njz 402).holds c' = false := by simp [Cond.holds, h1]
      rw [if_neg (by rw [hh]; decide), if_pos h1]
      obtain ⟨-, hw5, -⟩ := rt_RI_set (y := Cond.after (.njz 402) c') hQ' 1 le_rfl
      rw [DExec.Ep_eq (rt_dexec_insSeq _ (rt_noflip _ (by decide)) _)]
      exact hz _ hw5
  · rw [v400, v401]; simp

theorem r_loop_cb (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (v0 : I.vertices) (lb : ℕ)
    (hs : Standing Δ lam) (hI : ValidInput I Δ) (hO : OracleOK I.oracle Δ lb)
    (hv0 : v0 ∉ ctxD I []) {bern fac : Stmt} {C : ℕ → ℕ} {Kf : ℕ} (hB : BernOK bern C)
    (hCm : Monotone C) (hF : FacOK Δ lam fac Kf) {c : Config} (hP : ParamsOK Δ lam c)
    (y : Config) (h : RI Δ lam I v0 lb c y) (h5 : y.N 1005 = 0) :
    CostBound I.oracle (.loop (.njz 1005) (rBody bern fac)) y (rMw Δ lam C Kf)
      (rMb Δ lam C Kf lb) := by
  have hα := rt_alpha_pos Δ lam hs
  have hβ := lam.den_pos
  have hrat : lam.num.toNat + lam.den ≤ lam.den * (1 + 2 * lam.num.toNat) := by nlinarith
  intro n
  constructor
  · exact rt_loop_cost (Inv := RI Δ lam I v0 lb c) (fun x => x.word) (fun _ => rfl)
      (fun y hy => by
        have := rt_sz1 hy.2.2.2.2.2.2.1
        show y.word + (1 + sz (y.N 1005)) ≤ y.word + 2; omega)
      (fun y hy => hy) (rKbw Δ lam C Kf) (rMw Δ lam C Kf) _
      (fun y hy h5 m => r_body_done Δ lam I v0 lb hs hI hO hv0 hB hF hP
        (Cond.after (.njz 1005) y) hy h5 m)
      (fun y hy h5 m => (r_body_cost Δ lam I v0 lb hs hI hO hv0 hB hCm hF hP
        (Cond.after (.njz 1005) y) hy h5 m).1)
      (fun y hy h5 => r_prob Δ lam I v0 lb hO hB hP _ (Cond.after (.njz 1005) y) hy h5)
      (rt_ratio _ _ _ _ hrat) y h h5 n
  · exact rt_loop_cost (Inv := RI Δ lam I v0 lb c) (fun x => x.bit) (fun _ => rfl)
      (fun y hy => by
        have := rt_sz1 hy.2.2.2.2.2.2.1
        show y.bit + (1 + sz (y.N 1005)) ≤ y.bit + 2; omega)
      (fun y hy => hy) (rKbb Δ lam C Kf lb) (rMb Δ lam C Kf lb) _
      (fun y hy h5 m => r_body_done Δ lam I v0 lb hs hI hO hv0 hB hF hP
        (Cond.after (.njz 1005) y) hy h5 m)
      (fun y hy h5 m => (r_body_cost Δ lam I v0 lb hs hI hO hv0 hB hCm hF hP
        (Cond.after (.njz 1005) y) hy h5 m).2)
      (fun y hy h5 => r_prob Δ lam I v0 lb hO hB hP _ (Cond.after (.njz 1005) y) hy h5)
      (rt_ratio _ _ _ _ hrat) y h h5 n

theorem af_add {x y x0 y0 l : ℕ} (h1 : x ≤ (l + 1) * x0) (h2 : y ≤ (l + 1) * y0) :
    x + y ≤ (l + 1) * (x0 + y0) := by rw [Nat.mul_add]; omega

theorem af_c (x l : ℕ) : x ≤ (l + 1) * x := Nat.le_mul_of_pos_left x (Nat.succ_pos l)

theorem af_ml {x x0 l : ℕ} (k : ℕ) (h : x ≤ (l + 1) * x0) : k * x ≤ (l + 1) * (k * x0) :=
  calc k * x ≤ k * ((l + 1) * x0) := Nat.mul_le_mul_left k h
    _ = (l + 1) * (k * x0) := by ring

theorem af_mr {x x0 l : ℕ} (k : ℕ) (h : x ≤ (l + 1) * x0) : x * k ≤ (l + 1) * (x0 * k) :=
  calc x * k ≤ ((l + 1) * x0) * k := Nat.mul_le_mul_right k h
    _ = (l + 1) * (x0 * k) := by ring

theorem af_Ch (V l : ℕ) : Ch V + l ≤ (l + 1) * (Ch V + 0) := by
  have : 1 ≤ Ch V := by unfold Ch; omega
  nlinarith

theorem af_K (K l : ℕ) : K * (l + 1) ≤ (l + 1) * (K * (0 + 1)) := le_of_eq (by ring)

theorem af_qK3b (Δ : ℕ) (lam : ℚ) (Kf l : ℕ) : qK3b Δ lam Kf l ≤ (l + 1) * qK3b Δ lam Kf 0 := by
  unfold qK3b
  exact af_add (af_ml 4 (af_Ch _ l)) (af_add (af_mr 4 (af_K Kf l))
    (af_add (af_add (af_c 2 l) (af_c 1 l)) (af_ml 2 (af_Ch _ l))))

theorem af_qK2b (Δ : ℕ) (lam : ℚ) (C : ℕ → ℕ) (Kf l : ℕ) :
    qK2b Δ lam C Kf l ≤ (l + 1) * qK2b Δ lam C Kf 0 := by
  unfold qK2b
  exact af_add (af_ml 2 (af_Ch _ l)) (af_add (af_c _ l)
    (af_add (af_add (af_c 2 l) (af_c 1 l)) (af_qK3b Δ lam Kf l)))

theorem af_qKbb (Δ : ℕ) (lam : ℚ) (C : ℕ → ℕ) (Kf l : ℕ) :
    qKbb Δ lam C Kf l ≤ (l + 1) * qKbb Δ lam C Kf 0 := by
  unfold qKbb
  exact af_add (af_ml 2 (af_Ch _ l)) (af_add (af_c _ l)
    (af_add (af_add (af_c 2 l) (af_c 1 l)) (af_qK2b Δ lam C Kf l)))

theorem af_qCb (Δ : ℕ) (lam : ℚ) (C : ℕ → ℕ) (Kf l : ℕ) :
    qCb Δ lam C Kf l ≤ (l + 1) * qCb Δ lam C Kf 0 := by
  unfold qCb qMb
  exact af_add (af_ml 19 (af_Ch _ l)) (af_mr _ (af_add (af_qKbb Δ lam C Kf l) (af_c 6 l)))

theorem af_rKib (Δ : ℕ) (lam : ℚ) (C : ℕ → ℕ) (Kf l : ℕ) :
    rKib Δ lam C Kf l ≤ (l + 1) * rKib Δ lam C Kf 0 := by
  unfold rKib
  exact af_add (af_ml 5 (af_Ch _ l)) (af_add (af_qCb Δ lam C Kf l)
    (af_add (af_add (af_c 2 l) (af_c 1 l)) (af_ml 1 (af_Ch _ l))))

theorem af_rKinb (Δ : ℕ) (lam : ℚ) (C : ℕ → ℕ) (Kf l : ℕ) :
    rKinb Δ lam C Kf l ≤ (l + 1) * rKinb Δ lam C Kf 0 := by
  unfold rKinb
  exact af_add (af_ml (Δ + 1) (af_add (af_add (af_rKib Δ lam C Kf l) (af_c (2 * Δ) l))
    (af_c 3 l))) (af_c (2 * Δ + 3) l)

theorem af_rKafb (Δ : ℕ) (lam : ℚ) (l : ℕ) : rKafb Δ lam l ≤ (l + 1) * rKafb Δ lam 0 := by
  unfold rKafb
  exact af_add (af_c (2 * Δ + 2 + 1) l) (af_ml 2 (af_Ch _ l))

theorem af_rKbb (Δ : ℕ) (lam : ℚ) (C : ℕ → ℕ) (Kf l : ℕ) :
    rKbb Δ lam C Kf l ≤ (l + 1) * rKbb Δ lam C Kf 0 := by
  unfold rKbb
  exact af_add (af_ml 2 (af_Ch _ l)) (af_add (af_c _ l) (af_add (af_add (af_c 2 l) (af_c 1 l))
    (af_add (af_ml 1 (af_Ch _ l)) (af_add (af_rKinb Δ lam C Kf l) (af_rKafb Δ lam l)))))

theorem af_rTb (Δ : ℕ) (lam : ℚ) (C : ℕ → ℕ) (Kf Kn l : ℕ) :
    rTb Δ lam C Kf Kn l ≤ (l + 1) * rTb Δ lam C Kf Kn 0 := by
  unfold rTb rMb
  exact af_add (af_ml 7 (af_Ch _ l)) (af_add (af_K Kn l) (af_add (af_ml 3 (af_Ch _ l))
    (af_mr _ (af_add (af_rKbb Δ lam C Kf l) (af_c 6 l)))))

theorem rootCode_spec (node bern fac : Stmt) (hn : NodeSpec node) (hb : BernSpec bern)
    (hf : FacSpec fac) : RootSpec (rootCode node bern fac) := by
  obtain ⟨hnW, hnS⟩ := hn
  obtain ⟨hbW, C, hCm, hB⟩ := hb
  obtain ⟨hfW, hfS⟩ := hf
  refine ⟨rootCode_WF node bern fac hnW hbW hfW, fun Δ lam hs => ?_⟩
  obtain ⟨Kn, hKn⟩ := hnS Δ lam hs
  obtain ⟨Kf, hKf⟩ := hfS Δ lam hs
  refine ⟨rTw Δ lam C Kf Kn + rTb Δ lam C Kf Kn 0, fun I lb c hv hI hO hL hP hpin => ?_⟩
  intro R
  have hN : NodeOK Δ lam node Kn := hKn
  have hF : FacOK Δ lam fac Kf := hKf
  have hB' : BernOK bern C := hB
  have hv0 : (⟨c.Lm 0, hv⟩ : I.vertices) ∉ ctxD I [] := by rw [ctxD_nil]; exact hpin
  obtain ⟨cs, cn, ca, hDs, sD, hDn, nD, hDa, aD, hRI, h5⟩ :=
    r_pre Δ lam I lb hs hI hO hN c hv hL hP hv0
  refine ⟨fun n => ?_, fun f hf => r_law Δ lam I lb hs hI hO hB' hF hN c hv hL hP hpin f hf, ?_⟩
  · unfold rootCode
    refine AllDone_seq (fun x => x = cs) _ _ _ n c (AllDone_of_DExec hDs n) (fun x hx => ?_)
    rw [hx]
    refine AllDone_seq (fun x => x = cn) _ _ _ n cs (AllDone_of_DExec hDn n) (fun x hx => ?_)
    rw [hx]
    refine AllDone_seq (fun x => x = ca) _ _ _ n cn (AllDone_of_DExec hDa n) (fun x hx => ?_)
    rw [hx]
    exact r_outer_done Δ lam I ⟨c.Lm 0, hv⟩ lb hs hI hO hv0 hB' hF hP n ca hRI
  · have hcb : CostBound I.oracle (rootCode node bern fac) c (rTw Δ lam C Kf Kn)
        (rTb Δ lam C Kf Kn lb) := by
      unfold rootCode rTw rTb
      exact rt_cb_dexec hDs sD (rt_cb_dexec hDn nD (rt_cb_dexec hDa aD
        (r_loop_cb Δ lam I ⟨c.Lm 0, hv⟩ lb hs hI hO hv0 hB' hCm hF hP ca hRI h5)))
    refine rt_cb_mono hcb (by omega) ?_
    calc rTb Δ lam C Kf Kn lb ≤ (lb + 1) * rTb Δ lam C Kf Kn 0 := af_rTb Δ lam C Kf Kn lb
      _ ≤ (rTw Δ lam C Kf Kn + rTb Δ lam C Kf Kn 0) * (lb + 1) := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

end HCLS

end


