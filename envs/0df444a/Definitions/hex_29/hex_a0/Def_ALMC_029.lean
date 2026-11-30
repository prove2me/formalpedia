-- Prove2me | Definitions.hex_29.hex_a0.Def_ALMC_029
-- name    : ALMC_029
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:44:21.587342+00:00
-- url     : https://prove2.me/theorems/29a02e24-f173-5fc6-a2e6-90a0157957ac
-- title:
--   Almost-linear modular composition library, part 029
-- statement:
--   Part `ALMC_029` of the formal library behind the uniform almost-linear modular-composition circuits (Zhou--Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings, Theorem 1.1): the authors' division-free arithmetic and almost-linear modular-composition Lean developments (ported to this Mathlib), flat platform circuits, postfix circuit programs and their polynomial-time generation, and computable mirrors of the circuit builders. It contains the modules `Solutions.M.AL1LiftCore`, `Solutions.M.AL1LiftSem` in dependency order, each wrapped in its own section; it imports `Definitions.Def_ALMC_007`.
-- source:
--   Y. Zhou and M. Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings (Theorem 1.1); authors' Lean repositories almost-linear-modular-composition-lean and division-free-arithmetic-lean (Apache-2.0); modules listed in the description

import Definitions.hex_ab.hex_d0.Def_ALMC_007

section
namespace AlmostLinearModComp.Composition.M
open AlmostLinearModComp.Composition FC DivisionFree DivisionFree.PolynomialArithmetic
def zeroW (q : ℕ) : List Wire := (List.range q).map fun _ => .integer 0
def liftW (q : ℕ) (tab : List (List Wire)) : Wire → List Wire
  | .input i => (List.range q).map fun j => .input (i * q + j)
  | .integer z => (List.range q).map fun j => .integer (if j = 0 then z else 0)
  | .gate k => tab.getD k (zeroW q)
structure LS where
  gates : List RingGate
  tab : List (List Wire)
def liftSub (q : ℕ) (tab : List (List Wire)) (a b : Wire) (i : ℕ) : Wire :=
  (liftW q tab a ++ liftW q tab b).getD i (.integer 0)
def linGates (q : ℕ) (op : Wire → Wire → RingGate) (la lb : List Wire) : List RingGate :=
  (List.range q).map fun j => op (la.getD j (.integer 0)) (lb.getD j (.integer 0))
def newWires (q off : ℕ) : List Wire := (List.range q).map fun j => .gate (off + j)
def liftG (q : ℕ) (M : Circuit) (st : LS) : RingGate → LS
  | .add a b => ⟨st.gates ++ linGates q RingGate.add (liftW q st.tab a) (liftW q st.tab b),
      st.tab ++ [newWires q st.gates.length]⟩
  | .sub a b => ⟨st.gates ++ linGates q RingGate.sub (liftW q st.tab a) (liftW q st.tab b),
      st.tab ++ [newWires q st.gates.length]⟩
  | .mul a b => ⟨st.gates ++ M.gates.map (RingGate.subst (liftSub q st.tab a b) st.gates.length),
      st.tab ++ [M.outputs.map (Wire.subst (liftSub q st.tab a b) st.gates.length)]⟩
def liftState (q : ℕ) (M : Circuit) (gs : List RingGate) : LS := gs.foldl (liftG q M) ⟨[], []⟩
def flatLift (q : ℕ) (M F : Circuit) : Circuit :=
  ⟨(liftState q M F.gates).gates, F.outputs.flatMap (liftW q (liftState q M F.gates).tab)⟩
end AlmostLinearModComp.Composition.M
end
section
namespace AlmostLinearModComp.Composition.M
open AlmostLinearModComp.Composition FC DivisionFree DivisionFree.PolynomialArithmetic
def WB (n : ℕ) (w : Wire) : Prop := ∀ j, w = .gate j → j < n
def GB (n : ℕ) : RingGate → Prop
  | .add a b => WB n a ∧ WB n b
  | .sub a b => WB n a ∧ WB n b
  | .mul a b => WB n a ∧ WB n b
def TabB (n : ℕ) (tab : List (List Wire)) : Prop := ∀ e ∈ tab, ∀ w ∈ e, WB n w
theorem WB.mono {n m : ℕ} {w : Wire} (h : WB n w) (hnm : n ≤ m) : WB m w :=
  fun j hj => Nat.lt_of_lt_of_le (h j hj) hnm
theorem TabB.mono {n m : ℕ} {tab : List (List Wire)} (h : TabB n tab) (hnm : n ≤ m) : TabB m tab :=
  fun e he w hw => (h e he w hw).mono hnm
theorem WB_integer (n : ℕ) (z : ℤ) : WB n (.integer z) := fun _ h => by cases h
theorem WB_input (n i : ℕ) : WB n (.input i) := fun _ h => by cases h
theorem getD_mem_or {α : Type} {l : List α} {j : ℕ} {d : α} : l.getD j d ∈ l ∨ l.getD j d = d := by
  by_cases h : j < l.length
  · left; rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
  · right; exact List.getD_eq_default _ _ (by omega)
theorem liftW_WB {q n : ℕ} {tab : List (List Wire)} (ht : TabB n tab) (w : Wire) :
    ∀ w' ∈ liftW q tab w, WB n w' := by
  intro w' hw'
  cases w with
  | input i =>
    simp only [liftW, List.mem_map, List.mem_range] at hw'
    obtain ⟨j, -, rfl⟩ := hw'; exact WB_input _ _
  | integer z =>
    simp only [liftW, List.mem_map, List.mem_range] at hw'
    obtain ⟨j, -, rfl⟩ := hw'; exact WB_integer _ _
  | gate k =>
    simp only [liftW] at hw'
    rcases getD_mem_or (l := tab) (j := k) (d := zeroW q) with h | h
    · exact ht _ h _ hw'
    · rw [h] at hw'
      simp only [zeroW, List.mem_map, List.mem_range] at hw'
      obtain ⟨j, -, rfl⟩ := hw'; exact WB_integer _ _
theorem liftW_length {q : ℕ} {tab : List (List Wire)} (ht : ∀ e ∈ tab, e.length = q) (w : Wire) :
    (liftW q tab w).length = q := by
  cases w with
  | input i => simp [liftW]
  | integer z => simp [liftW]
  | gate k =>
    simp only [liftW]
    rcases getD_mem_or (l := tab) (j := k) (d := zeroW q) with h | h
    · exact ht _ h
    · rw [h]; simp [zeroW]
theorem getD_WB_of {l : List Wire} {n j : ℕ} (h : ∀ w ∈ l, WB n w) : WB n (l.getD j (.integer 0)) := by
  rcases getD_mem_or (l := l) (j := j) (d := .integer 0) with h' | h'
  · exact h _ h'
  · rw [h']; exact WB_integer _ _
theorem liftSub_WB {q n : ℕ} {tab : List (List Wire)} (ht : TabB n tab) (a b : Wire) (i : ℕ) :
    WB n (liftSub q tab a b i) := by
  apply getD_WB_of
  intro w hw
  rcases List.mem_append.mp hw with hw | hw
  · exact liftW_WB ht a w hw
  · exact liftW_WB ht b w hw
section sem
variable {R : Type} [CommRing R]
theorem wval_append_WB (X V W : List R) {w : Wire} (h : WB V.length w) :
    wval X (V ++ W) w = wval X V w :=
  wval_append_of_lt X V W w h
theorem gval_append_GB (X V W : List R) {g : RingGate} (h : GB V.length g) :
    gval X (V ++ W) g = gval X V g := by
  cases g with
  | add a b => simp only [gval, wval_append_WB X V W h.1, wval_append_WB X V W h.2]
  | sub a b => simp only [gval, wval_append_WB X V W h.1, wval_append_WB X V W h.2]
  | mul a b => simp only [gval, wval_append_WB X V W h.1, wval_append_WB X V W h.2]
theorem foldl_old (X V : List R) (hs : List RingGate) (h : ∀ g ∈ hs, GB V.length g)
    (acc : List R) :
    hs.foldl (fun vals g => vals ++ [gval X vals g]) (V ++ acc) =
      V ++ acc ++ hs.map (gval X V) := by
  induction hs generalizing acc with
  | nil => simp
  | cons g hs ih =>
    simp only [List.foldl_cons, List.map_cons]
    rw [List.append_assoc V acc, gval_append_GB X V acc (h g List.mem_cons_self),
      List.append_assoc, ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))]
    simp
theorem gvals_append_old (X : List R) (gs hs : List RingGate)
    (h : ∀ g ∈ hs, GB gs.length g) :
    gvals X (gs ++ hs) = gvals X gs ++ hs.map (gval X (gvals X gs)) := by
  rw [gvals_append]
  have := foldl_old X (gvals X gs) hs (by rwa [gvals_length]) []
  simpa using this
variable (q : ℕ)
noncomputable def phi (l : List R) : TruncatedRing R q := toTruncated (fun j : Fin q => l.getD j.val 0)
theorem phi_map_range (f : ℕ → R) :
    phi q ((List.range q).map f) = toTruncated (fun j : Fin q => f j.val) := by
  unfold phi; congr 1; funext j
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp
theorem phi_range_getD (l : List R) :
    phi q ((List.range q).map fun j => l.getD j 0) = phi q l := by
  rw [phi_map_range]; rfl
theorem phi_map_eq (l : List Wire) (hl : l.length = q) (f : Wire → R) :
    phi q (l.map f) = toTruncated (fun j : Fin q => f (l.getD j.val (.integer 0))) := by
  unfold phi; congr 1; funext j
  have hj : j.val < l.length := by rw [hl]; exact j.isLt
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ hj]
  simp
theorem toTruncated_sub' (x y : Fin q → R) :
    toTruncated (x - y) = toTruncated x - toTruncated y := by
  rw [sub_eq_add_neg, toTruncated_add, toTruncated_neg, ← sub_eq_add_neg]
structure Inv (X : List R) (st : LS) (VT : List (TruncatedRing R q)) : Prop where
  len : st.tab.length = VT.length
  elen : ∀ e ∈ st.tab, e.length = q
  bnd : TabB st.gates.length st.tab
  val : ∀ k, k < st.tab.length →
    phi q ((st.tab.getD k []).map (wval X (gvals X st.gates))) = VT.getD k 0
variable {q}
theorem Inv.liftW_val {X : List R} {xT : List (TruncatedRing R q)}
    (hx : ∀ i, phi q ((List.range q).map fun j => X.getD (i * q + j) 0) = xT.getD i 0)
    {st : LS} {VT : List (TruncatedRing R q)} (I : Inv q X st VT) (w : Wire) :
    phi q ((liftW q st.tab w).map (wval X (gvals X st.gates))) = wval xT VT w := by
  cases w with
  | input i =>
    simp only [liftW, List.map_map, wval]
    rw [← hx i]; rfl
  | integer z =>
    simp only [liftW, List.map_map, wval]
    rw [phi_map_range]
    have : (fun j : Fin q => ((Function.comp (wval X (gvals X st.gates))
        (fun j : ℕ => Wire.integer (if j = 0 then z else 0))) j.val)) =
        fun j : Fin q => if j.val = 0 then (z : R) else 0 := by
      funext j; simp only [Function.comp, wval]; split_ifs <;> simp
    rw [this, toTruncated_constant]
    simp
  | gate k =>
    simp only [liftW, wval]
    by_cases hk : k < st.tab.length
    · have e1 : st.tab.getD k (zeroW q) = st.tab.getD k [] := by
        rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk]
      rw [e1]; exact I.val k hk
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by rw [← I.len]; omega)]
      simp only [zeroW, List.map_map]
      rw [phi_map_range]
      have : (fun j : Fin q => ((Function.comp (wval X (gvals X st.gates))
          (fun _ : ℕ => Wire.integer 0)) j.val)) = fun _ => 0 := by
        funext j; simp [wval]
      rw [this]; exact toTruncated_zero
theorem tab_old_val (X : List R) {tab : List (List Wire)} {n : ℕ} (hb : TabB n tab)
    (V W : List R) (hV : V.length = n) (k : ℕ) :
    (tab.getD k []).map (wval X (V ++ W)) = (tab.getD k []).map (wval X V) := by
  apply List.map_congr_left
  intro w hw
  apply wval_append_WB
  rw [hV]
  rcases getD_mem_or (l := tab) (j := k) (d := []) with h | h
  · exact hb _ h _ hw
  · rw [h] at hw; simp at hw
theorem linGates_GB {n q : ℕ} (op : Wire → Wire → RingGate) (hop : ∀ u v, GB n (op u v) ↔ WB n u ∧ WB n v)
    {la lb : List Wire} (ha : ∀ w ∈ la, WB n w) (hb : ∀ w ∈ lb, WB n w) :
    ∀ g ∈ linGates q op la lb, GB n g := by
  intro g hg
  simp only [linGates, List.mem_map, List.mem_range] at hg
  obtain ⟨j, -, rfl⟩ := hg
  exact (hop _ _).2 ⟨getD_WB_of ha, getD_WB_of hb⟩
theorem newWires_val (X V W : List R) (hW : W.length = q) :
    (newWires q V.length).map (wval X (V ++ W)) = W := by
  apply List.ext_getElem
  · simp [newWires, hW]
  · intro i h1 h2
    simp only [newWires, List.getElem_map, List.getElem_range, wval]
    rw [List.getD_append_right _ _ _ _ (by omega)]
    simp [List.getElem?_eq_getElem h2]
theorem Inv.step_lin {X : List R} {xT : List (TruncatedRing R q)}
    (hx : ∀ i, phi q ((List.range q).map fun j => X.getD (i * q + j) 0) = xT.getD i 0)
    {st : LS} {VT : List (TruncatedRing R q)} (I : Inv q X st VT)
    (op : Wire → Wire → RingGate) (hop : ∀ n u v, GB n (op u v) ↔ WB n u ∧ WB n v)
    (fR : R → R → R) (fT : TruncatedRing R q → TruncatedRing R q → TruncatedRing R q)
    (hgv : ∀ (Y V : List R) u v, gval Y V (op u v) = fR (wval Y V u) (wval Y V v))
    (hphi : ∀ x y : Fin q → R, toTruncated (fun j => fR (x j) (y j)) = fT (toTruncated x) (toTruncated y))
    (a b : Wire) :
    Inv q X ⟨st.gates ++ linGates q op (liftW q st.tab a) (liftW q st.tab b),
      st.tab ++ [newWires q st.gates.length]⟩
      (VT ++ [fT (wval xT VT a) (wval xT VT b)]) := by
  set la := liftW q st.tab a
  set lb := liftW q st.tab b
  have hla : ∀ w ∈ la, WB st.gates.length w := liftW_WB I.bnd a
  have hlb : ∀ w ∈ lb, WB st.gates.length w := liftW_WB I.bnd b
  have hGB := linGates_GB (q := q) op (hop _) hla hlb
  have hvals : gvals X (st.gates ++ linGates q op la lb) =
      gvals X st.gates ++ (linGates q op la lb).map (gval X (gvals X st.gates)) :=
    gvals_append_old X _ _ hGB
  have hVL : (gvals X st.gates).length = st.gates.length := gvals_length _ _
  have hlinlen : ((linGates q op la lb).map (gval X (gvals X st.gates))).length = q := by
    simp [linGates]
  refine ⟨by simp [I.len], ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact I.elen e he
    · simp at he; subst he; simp [newWires]
  · intro e he w hw
    rcases List.mem_append.mp he with he | he
    · exact (I.bnd e he w hw).mono (by simp)
    · simp at he; subst he
      simp only [newWires, List.mem_map, List.mem_range] at hw
      obtain ⟨j, hj, rfl⟩ := hw
      intro j' hj'; cases hj'; simp [linGates]; omega
  · intro k hk
    simp only [List.length_append, List.length_singleton] at hk
    simp only [hvals]
    by_cases hk' : k < st.tab.length
    · rw [List.getD_append _ _ _ _ hk', tab_old_val X I.bnd _ _ hVL,
        List.getD_append _ _ _ _ (by rw [← I.len]; exact hk')]
      exact I.val k hk'
    · have hkk : k = st.tab.length := by omega
      subst hkk
      rw [List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self,
        List.getD_append_right _ _ _ _ (by rw [I.len]), I.len, Nat.sub_self]
      simp only [List.getD_cons_zero]
      rw [← hVL, newWires_val X _ _ hlinlen]
      rw [← I.liftW_val hx a, ← I.liftW_val hx b]
      have hla' : la.length = q := liftW_length I.elen a
      have hlb' : lb.length = q := liftW_length I.elen b
      rw [phi_map_eq q la hla', phi_map_eq q lb hlb', ← hphi]
      unfold phi; congr 1; funext j
      rw [List.getD_eq_getElem _ _ (by simp [linGates])]
      simp [linGates, hgv]
theorem Inv.step_mul {X : List R} {xT : List (TruncatedRing R q)}
    (hx : ∀ i, phi q ((List.range q).map fun j => X.getD (i * q + j) 0) = xT.getD i 0)
    {M : Circuit} (hMout : M.outputs.length = q) (hMok : OutOK M)
    (hM : ∀ u v : List R, u.length = q → v.length = q →
      phi q (leval M (u ++ v)) = phi q u * phi q v)
    {st : LS} {VT : List (TruncatedRing R q)} (I : Inv q X st VT) (a b : Wire) :
    Inv q X (liftG q M st (.mul a b)) (VT ++ [gval xT VT (.mul a b)]) := by
  set σ := liftSub q st.tab a b
  set la := liftW q st.tab a
  set lb := liftW q st.tab b
  set VL := gvals X st.gates
  have hVL : VL.length = st.gates.length := gvals_length _ _
  have hla' : la.length = q := liftW_length I.elen a
  have hlb' : lb.length = q := liftW_length I.elen b
  set y := (la ++ lb).map (wval X VL)
  have hσ : ∀ i (W' : List R), wval X (VL ++ W') (σ i) = y.getD i 0 := by
    intro i W'
    rw [wval_append_WB X VL W' (by rw [hVL]; exact liftSub_WB I.bnd a b i)]
    simp only [σ, liftSub, y]
    by_cases hi : i < (la ++ lb).length
    · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by simpa using hi)]
      simp only [y, ← List.map_append, List.getElem_map]
    · have hq : 2 * q ≤ i := by
        simp only [List.length_append, hla', hlb'] at hi; omega
      rw [List.getD_eq_default _ _ (by
          simp only [List.length_append, liftW_length I.elen, la, lb]; omega),
        List.getD_eq_default _ _ (by
          simp only [y, List.length_map, List.length_append, liftW_length I.elen, la, lb]; omega)]
      simp [wval]
  have hvals : gvals X (st.gates ++ M.gates.map (RingGate.subst σ st.gates.length)) =
      VL ++ gvals y M.gates := gvals_subst X y st.gates M.gates σ hσ
  have hout : (M.outputs.map (Wire.subst σ st.gates.length)).map (wval X (VL ++ gvals y M.gates)) =
      leval M y := by
    rw [List.map_map]; unfold leval
    apply List.map_congr_left
    intro w hw
    exact wval_subst X y VL (gvals y M.gates) σ st.gates.length hVL (fun i W' => hσ i W') w
  show Inv q X ⟨st.gates ++ M.gates.map (RingGate.subst σ st.gates.length),
      st.tab ++ [M.outputs.map (Wire.subst σ st.gates.length)]⟩ _
  refine ⟨by simp [I.len], ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact I.elen e he
    · simp at he; subst he; simp [hMout]
  · intro e he w hw
    rcases List.mem_append.mp he with he | he
    · exact (I.bnd e he w hw).mono (by simp)
    · simp at he; subst he
      simp only [List.mem_map] at hw
      obtain ⟨w0, hw0, rfl⟩ := hw
      cases w0 with
      | input i => exact (liftSub_WB I.bnd a b i).mono (by simp)
      | integer z => exact WB_integer _ _
      | gate j =>
        intro j' hj'
        simp only [Wire.subst, Wire.gate.injEq] at hj'
        have := hMok _ hw0 j rfl
        simp; omega
  · intro k hk
    simp only [List.length_append, List.length_singleton] at hk
    simp only [hvals]
    by_cases hk' : k < st.tab.length
    · rw [List.getD_append _ _ _ _ hk', tab_old_val X I.bnd _ _ hVL,
        List.getD_append _ _ _ _ (by rw [← I.len]; exact hk')]
      exact I.val k hk'
    · have hkk : k = st.tab.length := by omega
      subst hkk
      rw [List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self,
        List.getD_append_right _ _ _ _ (by rw [I.len]), I.len, Nat.sub_self]
      simp only [List.getD_cons_zero]
      rw [hout]
      simp only [y, List.map_append]
      rw [hM _ _ (by simpa using hla') (by simpa using hlb'), I.liftW_val hx a, I.liftW_val hx b]
      rfl
theorem Inv.step {X : List R} {xT : List (TruncatedRing R q)}
    (hx : ∀ i, phi q ((List.range q).map fun j => X.getD (i * q + j) 0) = xT.getD i 0)
    {M : Circuit} (hMout : M.outputs.length = q) (hMok : OutOK M)
    (hM : ∀ u v : List R, u.length = q → v.length = q →
      phi q (leval M (u ++ v)) = phi q u * phi q v)
    {st : LS} {VT : List (TruncatedRing R q)} (I : Inv q X st VT) (g : RingGate) :
    Inv q X (liftG q M st g) (VT ++ [gval xT VT g]) := by
  cases g with
  | add a b =>
    exact I.step_lin hx RingGate.add (fun _ _ _ => Iff.rfl) (· + ·) (· + ·)
      (fun _ _ _ _ => rfl) (fun x y => toTruncated_add x y) a b
  | sub a b =>
    exact I.step_lin hx RingGate.sub (fun _ _ _ => Iff.rfl) (· - ·) (· - ·)
      (fun _ _ _ _ => rfl) (fun x y => toTruncated_sub' q x y) a b
  | mul a b => exact I.step_mul hx hMout hMok hM a b
theorem Inv.foldl {X : List R} {xT : List (TruncatedRing R q)}
    (hx : ∀ i, phi q ((List.range q).map fun j => X.getD (i * q + j) 0) = xT.getD i 0)
    {M : Circuit} (hMout : M.outputs.length = q) (hMok : OutOK M)
    (hM : ∀ u v : List R, u.length = q → v.length = q →
      phi q (leval M (u ++ v)) = phi q u * phi q v) (gs : List RingGate) :
    ∀ (st : LS) (VT : List (TruncatedRing R q)), Inv q X st VT →
      Inv q X (gs.foldl (liftG q M) st) (gs.foldl (fun vals g => vals ++ [gval xT vals g]) VT) := by
  induction gs with
  | nil => intro st VT I; exact I
  | cons g gs ih => intro st VT I; exact ih _ _ (I.step hx hMout hMok hM g)
theorem getD_flatMap_block {α β : Type} (g : α → List β) (hg : ∀ w, (g w).length = q) (d : β) :
    ∀ (outs : List α) (o : ℕ) (ho : o < outs.length) (j : ℕ), j < q →
      (outs.flatMap g).getD (o * q + j) d = (g outs[o]).getD j d := by
  intro outs
  induction outs with
  | nil => intro o ho; simp at ho
  | cons w ws ih =>
    intro o ho j hj
    rw [List.flatMap_cons]
    rcases o with _ | o
    · simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      exact List.getD_append _ _ _ _ (by rw [hg]; exact hj)
    · rw [List.getD_append_right _ _ _ _ (by rw [hg]; nlinarith), hg]
      have : (o + 1) * q + j - q = o * q + j := by rw [Nat.succ_mul]; omega
      rw [this, ih o (by simpa using ho) j hj]
      simp
theorem flatLift_block {X : List R} {xT : List (TruncatedRing R q)}
    (hx : ∀ i, phi q ((List.range q).map fun j => X.getD (i * q + j) 0) = xT.getD i 0)
    {M : Circuit} (hMout : M.outputs.length = q) (hMok : OutOK M)
    (hM : ∀ u v : List R, u.length = q → v.length = q →
      phi q (leval M (u ++ v)) = phi q u * phi q v) (F : Circuit) (o : ℕ)
    (ho : o < F.outputs.length) :
    phi q ((List.range q).map fun j => (leval (flatLift q M F) X).getD (o * q + j) 0) =
      (leval F xT).getD o 0 := by
  have I := Inv.foldl hx hMout hMok hM F.gates ⟨[], []⟩ []
    ⟨rfl, by simp, by simp [TabB], by simp⟩
  set st := liftState q M F.gates with hst
  have I' : Inv q X st (gvals xT F.gates) := I
  have hlen : ∀ w, ((liftW q st.tab w).map (wval X (gvals X st.gates))).length = q := by
    intro w; simp [liftW_length I'.elen]
  have hblk : (List.range q).map (fun j => (leval (flatLift q M F) X).getD (o * q + j) 0) =
      (List.range q).map (fun j =>
        ((liftW q st.tab F.outputs[o]).map (wval X (gvals X st.gates))).getD j 0) := by
    apply List.map_congr_left
    intro j hj
    simp only [List.mem_range] at hj
    unfold leval flatLift
    simp only []
    rw [List.map_flatMap]
    exact getD_flatMap_block (q := q) _ hlen 0 F.outputs o ho j hj
  rw [hblk, phi_range_getD, I'.liftW_val hx]
  unfold leval
  rw [List.getD_eq_getElem _ _ (by simpa using ho)]
  simp
end sem
end AlmostLinearModComp.Composition.M
end


