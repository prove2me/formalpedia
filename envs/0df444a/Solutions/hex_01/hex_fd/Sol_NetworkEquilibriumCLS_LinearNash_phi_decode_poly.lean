-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.phi_decode_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:25:05.550015+00:00
-- url     : https://prove2.me/submissions/7506e108-88fd-40e8-b403-906427b6774a

import Definitions.hex_f6.hex_56.Def_LinearChoresCLS_LinearNashCodec
import Definitions.hex_3e.hex_d2.Def_NetworkEquilibriumCLS_LinearNash_BilinearPotential
import Definitions.hex_37.hex_c6.Def_NetworkEquilibriumCLS_LinearNash_Encoding
import Theorems.hex_81.hex_8d.Thm_NadlerCLS_decoder_of_clib
import Theorems.hex_cf.hex_b9.Thm_CookPvsNP_polyTimeComputable_pairFst
import Theorems.hex_80.hex_c3.Thm_CookPvsNP_polyTimeComputable_tagged_pair
import Theorems.hex_02.hex_8c.Thm_CookPvsNP_polyTimeComputable_comp
set_option autoImplicit false

namespace QTAux
open Turing.MultiTapeTM
open Encoding (encRat)
open LinearChoresCLS.Codec

def mOf (x : List Bool) : ℕ := min x.length (natVal x)
def zsOf (y : List Bool) : List ℚ := (ratsOf y).1

theorem mOf_poly : ComputableInPolyTime mOf encBits encUnary := by
  unfold mOf
  exact ComputableInPolyTime.binary_min_unary' (by fun_prop) (.of_tidy natVal_poly)
theorem zsOf_poly : ComputableInPolyTime zsOf encBits (encList encRat) := by
  unfold zsOf
  exact .of_tidy ((ComputableTidilyInPolyTime.fst _ _).comp ratsOf_poly)

def fcL (m : ℕ) (zs : List ℚ) (q : ℕ) : ℚ :=
  (zs.getD (q * (2 * m + 2) + 2 * m) 0 + zs.getD (q * (2 * m + 2) + 2 * m + 1) 0) / 2

theorem fcL_poly : ComputableInPolyTime (fun a : ℕ × List ℚ × ℕ => fcL a.1 a.2.1 a.2.2)
    (encPair encUnary (encPair (encList encRat) encUnary)) encRat := by
  unfold fcL; fun_prop


@[fun_prop] theorem fcL_p {α : Type} {input : α ↪ List Bool} {m q : α → ℕ} {zs : α → List ℚ}
    (hm : ComputableInPolyTime m input encUnary) (hz : ComputableInPolyTime zs input (encList encRat))
    (hq : ComputableInPolyTime q input encUnary) :
    ComputableInPolyTime (fun a => fcL (m a) (zs a) (q a)) input encRat :=
  fcL_poly.comp (f := fun a : ℕ × List ℚ × ℕ => fcL a.1 a.2.1 a.2.2) (g := fun a => (m a, zs a, q a))
    (hm.prod (hz.prod hq))

def nL (m : ℕ) (zs : List ℚ) : ℕ := zs.length / (2 * m + 2)

def fracQs (m : ℕ) (zs : List ℚ) : List ℕ :=
  (List.range (nL m zs)).filter (fun q => decide (0 < fcL m zs q) && decide (fcL m zs q < 1))

def wL (m : ℕ) (zs : List ℚ) (q : ℕ) : List ℚ :=
  (List.range m).map fun i => (zs.getD (q * (2 * m + 2) + i) 0 + zs.getD (q * (2 * m + 2) + m + i) 0) / 2

attribute [local irreducible] fcL in
theorem fracQs_poly : ComputableInPolyTime (fun a : ℕ × List ℚ => fracQs a.1 a.2)
    (encPair encUnary (encList encRat)) (encList encUnary) := by
  unfold fracQs nL; fun_prop

theorem wL_poly : ComputableInPolyTime (fun a : ℕ × List ℚ × ℕ => wL a.1 a.2.1 a.2.2)
    (encPair encUnary (encPair (encList encRat) encUnary)) (encList encRat) := by
  unfold wL; fun_prop


@[fun_prop] theorem fracQs_p {α : Type} {input : α ↪ List Bool} {m : α → ℕ} {zs : α → List ℚ}
    (hm : ComputableInPolyTime m input encUnary) (hz : ComputableInPolyTime zs input (encList encRat)) :
    ComputableInPolyTime (fun a => fracQs (m a) (zs a)) input (encList encUnary) :=
  fracQs_poly.comp (f := fun a : ℕ × List ℚ => fracQs a.1 a.2) (g := fun a => (m a, zs a)) (hm.prod hz)

@[fun_prop] theorem wL_p {α : Type} {input : α ↪ List Bool} {m q : α → ℕ} {zs : α → List ℚ}
    (hm : ComputableInPolyTime m input encUnary) (hz : ComputableInPolyTime zs input (encList encRat))
    (hq : ComputableInPolyTime q input encUnary) :
    ComputableInPolyTime (fun a => wL (m a) (zs a) (q a)) input (encList encRat) :=
  wL_poly.comp (f := fun a : ℕ × List ℚ × ℕ => wL a.1 a.2.1 a.2.2) (g := fun a => (m a, zs a, q a))
    (hm.prod (hz.prod hq))

@[fun_prop] theorem lnRatList_p {α : Type} {input : α ↪ List Bool} {f : α → List ℚ}
    (hf : ComputableInPolyTime f input (encList encRat)) :
    ComputableInPolyTime (fun a => NetworkEquilibriumCLS.LinearNash.encList
      NetworkEquilibriumCLS.LinearNash.encRat (f a)) input encBits :=
  .of_tidy (lnRatList_poly.comp hf.tidy)

def Hf (p : List Bool × List Bool) : List Bool :=
  if (fracQs (mOf p.1) (zsOf p.2)).length = 0 then [false]
  else true :: NetworkEquilibriumCLS.LinearNash.encList NetworkEquilibriumCLS.LinearNash.encRat
    (wL (mOf p.1) (zsOf p.2) ((fracQs (mOf p.1) (zsOf p.2)).getD 0 0))

attribute [local irreducible] fracQs wL mOf zsOf in
theorem Hf_poly : ComputableInPolyTime Hf (encPair encBits encBits) encBits := by
  have h1 := mOf_poly; have h2 := zsOf_poly
  unfold Hf; fun_prop


def Bf (p : List Bool × List Bool) : List Bool :=
  (List.range (nL (mOf p.1) (zsOf p.2))).flatMap
    (fun q => [decide (fcL (mOf p.1) (zsOf p.2) q ≤ 1) && decide (1 ≤ fcL (mOf p.1) (zsOf p.2) q)])

attribute [local irreducible] fcL mOf zsOf in
theorem Bf_poly : ComputableInPolyTime Bf (encPair encBits encBits) encBits := by
  have h1 := mOf_poly; have h2 := zsOf_poly
  unfold Bf nL
  exact ComputableInPolyTime.flatMapToBitsWithInput (by fun_prop) (by fun_prop)

def Pf (p : List Bool × List Bool) : List Bool := if p.1.headD false then p.1.tail else p.2

theorem Pf_poly : ComputableInPolyTime Pf (encPair encBits encBits) encBits := by
  unfold Pf; fun_prop

end QTAux

namespace QTAux
open NetworkEquilibriumCLS.LinearNash LinearChoresCLS.Codec

theorem n_le_len {n : ℕ} (p : Quadratic n) : n ≤ (encQuadratic p).length := by
  have hrow : ∀ (l : List (List ℚ)), l.length ≤ (l.flatMap fun r => encList encRat r).length := by
    intro l; induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      have : 1 ≤ (encList encRat a).length := by
        simp [encList, encNat]; omega
      omega
  have h := hrow (List.ofFn fun i => List.ofFn (p.Q i))
  rw [List.length_ofFn] at h
  have e : (encList (encList encRat) (List.ofFn fun i => List.ofFn (p.Q i))).length =
      (encNat (List.ofFn fun i => List.ofFn (p.Q i)).length).length +
      ((List.ofFn fun i => List.ofFn (p.Q i)).flatMap fun r => encList encRat r).length := by
    rw [encList, List.length_append]
  unfold encQuadratic
  rw [List.length_append, List.length_append, e]
  omega

theorem mOf_spec {m : ℕ} (p : Quadratic m) : mOf (encQuadratic p) = m := by
  have h1 : natVal (encQuadratic p) = m := by
    unfold encQuadratic; rw [List.append_assoc]; exact natVal_spec _ _
  unfold mOf; rw [h1]; exact min_eq_right (n_le_len p)

theorem zsOf_spec (zs : List ℚ) : zsOf (encList encRat zs) = zs := by
  have := ratsOf_spec zs []
  rw [List.append_nil] at this
  unfold zsOf; rw [this]

theorem find_eq (m : ℕ) (zs : List ℚ) :
    (List.range (zs.length / (2 * m + 2))).find?
      (fun q => decide (0 < flatControl m zs q ∧ flatControl m zs q < 1)) = (fracQs m zs).head? := by
  unfold fracQs nL
  rw [List.head?_filter]
  congr 1
  funext q
  simp [flatControl, fcL]

theorem Hf_inl {m : ℕ} (p : Quadratic m) (zs w : List ℚ) (h : bilinearDecode m zs = .inl w) :
    Hf (encQuadratic p, encList encRat zs) = true :: encList encRat w := by
  unfold bilinearDecode at h
  simp only at h
  rw [find_eq] at h
  unfold Hf
  simp only [mOf_spec, zsOf_spec]
  cases hq : (fracQs m zs) with
  | nil => rw [hq] at h; simp at h
  | cons q qs =>
    rw [hq] at h
    simp only [List.head?_cons, Sum.inl.injEq] at h
    simp only [List.length_cons, Nat.add_one_ne_zero, if_false, List.getD_cons_zero]
    rw [← h]; rfl

theorem dec_eq1 (r : ℚ) : (decide (r ≤ 1) && decide (1 ≤ r)) = decide (r = 1) := by
  by_cases h : r = 1
  · subst h; simp
  · have : ¬ (r ≤ 1 ∧ 1 ≤ r) := fun hc => h (le_antisymm hc.1 hc.2)
    simp only [h, decide_false]
    rw [← Bool.decide_and]; simp only [this, decide_false]

theorem flatMap_single {α β : Type} (l : List α) (f : α → β) : l.flatMap (fun q => [f q]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem Hf_inr {m : ℕ} (p : Quadratic m) (zs : List ℚ) (b : List Bool) (h : bilinearDecode m zs = .inr b) :
    Hf (encQuadratic p, encList encRat zs) = [false] ∧ Bf (encQuadratic p, encList encRat zs) = b := by
  unfold bilinearDecode at h
  simp only at h
  rw [find_eq] at h
  unfold Hf Bf
  simp only [mOf_spec, zsOf_spec]
  cases hq : (fracQs m zs) with
  | cons q qs => rw [hq] at h; simp at h
  | nil =>
    rw [hq] at h
    simp only [List.head?_nil, Sum.inr.injEq] at h
    refine ⟨by simp, ?_⟩
    rw [← h, flatMap_single]
    unfold nL
    apply List.map_congr_left
    intro q _
    rw [dec_eq1]; rfl

end QTAux

open NetworkEquilibriumCLS.LinearNash QTAux in
theorem solution : ∀ gB : List (Option (Bool ⊕ Bool)) → List Bool, PolyTime gB →
    ∃ D : List (Option (Bool ⊕ Bool)) → List Bool, PolyTime D ∧
      ∀ (m : ℕ) (p : Quadratic m) (zs : List ℚ),
        (∀ w, bilinearDecode m zs = .inl w →
          D (pairCode (encQuadratic p) (encList encRat zs)) = encList encRat w) ∧
        (∀ b, bilinearDecode m zs = .inr b →
          D (pairCode (encQuadratic p) (encList encRat zs)) = gB (pairCode (encQuadratic p) b)) := by
  intro gB hgB
  obtain ⟨dH, hdH, sH⟩ := NadlerCLS.decoder_of_clib Hf Hf_poly
  obtain ⟨dB, hdB, sB⟩ := NadlerCLS.decoder_of_clib Bf Bf_poly
  obtain ⟨dP, hdP, sP⟩ := NadlerCLS.decoder_of_clib Pf Pf_poly
  obtain ⟨fst, hfst, sfst⟩ := CookPvsNP.polyTimeComputable_pairFst Bool Bool
  have hT1 := CookPvsNP.polyTimeComputable_tagged_pair fst dB hfst hdB
  have hV := CookPvsNP.polyTimeComputable_comp _ gB hT1 hgB
  have hT2 := CookPvsNP.polyTimeComputable_tagged_pair dH _ hdH hV
  have hD := CookPvsNP.polyTimeComputable_comp _ dP hT2 hdP
  refine ⟨_, hD, fun m p zs => ?_⟩
  have key : ∀ w : List (Option (Bool ⊕ Bool)), w = pairCode (encQuadratic p) (encList encRat zs) →
      (dP ∘ fun x => (dH x).map (some ∘ Sum.inl) ++ none ::
        ((gB ∘ fun x => (fst x).map (some ∘ Sum.inl) ++ none :: (dB x).map (some ∘ Sum.inr)) x).map
          (some ∘ Sum.inr)) w =
      Pf (Hf (encQuadratic p, encList encRat zs),
        gB (pairCode (encQuadratic p) (Bf (encQuadratic p, encList encRat zs)))) := by
    rintro w rfl
    simp only [Function.comp_apply, pairCode]
    rw [sH, sB, sfst, sP]
  refine ⟨fun w hw => ?_, fun b hb => ?_⟩
  · rw [key _ rfl, Hf_inl p zs w hw]; rfl
  · obtain ⟨h1, h2⟩ := Hf_inr p zs b hb
    rw [key _ rfl, h1, h2]; rfl
