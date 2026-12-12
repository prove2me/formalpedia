-- Prove2me | solution 1 for CoupledLayerProduct.concatenated_gauging
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-12T10:25:10.493357+00:00
-- url     : https://prove2.me/submissions/ee993fc3-2175-4100-9d44-53f8441f9e1e

import Theorems.hex_79.hex_76.Thm_CoupledLayerProduct_tensor_terms_form_product_code
import Mathlib
import Definitions.hex_bd.hex_90.Def_CoupledLayerProduct_Basic
import Definitions.hex_6d.hex_54.Def_CoupledLayerProduct_Tensor
import Definitions.hex_f4.hex_d8.Def_CoupledLayerProduct_Concatenated
namespace CoupledLayerProduct

open scoped BigOperators

private theorem coupled_Xsum {T Ω : Type*} [Fintype T] (f : T → Ω → ZMod 2) :
    Xop (∑ i, f i) = ∑ i, Xop (f i) :=
  map_sum (AddMonoidHom.inl (Ω → ZMod 2) (Ω → ZMod 2)) f _

private theorem coupled_Zsum {T Ω : Type*} [Fintype T] (f : T → Ω → ZMod 2) :
    Zop (∑ i, f i) = ∑ i, Zop (f i) :=
  map_sum (AddMonoidHom.inr (Ω → ZMod 2) (Ω → ZMod 2)) f _

variable {A1 Q1 B1 A2 Q2 B2 : Type*}
  [Fintype A1] [Fintype Q1] [Fintype B1] [Fintype A2] [Fintype Q2] [Fintype B2]
  [DecidableEq A1] [DecidableEq Q1] [DecidableEq B1]
  [DecidableEq A2] [DecidableEq Q2] [DecidableEq B2]
  (C1 : CSSCode A1 Q1 B1) (C2 : CSSCode A2 Q2 B2)

private theorem coupled_alpha_check (q : Q1) (a : A2) :
    alpha C1 C2 q a = Xop (tensorXCheck C1 C2 (Sum.inr (q,a))) := by
  apply Prod.ext
  rotate_left
  · rfl
  funext u
  rcases u with ⟨a',b'⟩ | (⟨q',s⟩ | ⟨b',a'⟩)
  all_goals simp [alpha, Xop, tensorXCheck, eAB, eQQ, eBA, Pi.single_apply, Prod.ext_iff,
    Finset.sum_apply, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq, ite_and] <;>
      try (split_ifs <;> simp_all)

private theorem coupled_beta_check (q : Q1) (b : B2) :
    beta C1 C2 q b = Zop (tensorZCheck C1 C2 (Sum.inr (q,b))) := by
  apply Prod.ext
  · rfl
  funext u
  rcases u with ⟨a',b'⟩ | (⟨q',s⟩ | ⟨b',a'⟩)
  all_goals simp [beta, Zop, tensorZCheck, eAB, eQQ, eBA, Pi.single_apply, Prod.ext_iff,
    Finset.sum_apply, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq, ite_and] <;>
      try (split_ifs <;> simp_all)

private theorem coupled_xi_check (a : A1) (q : Q2) :
    xi C1 C2 a q = Xop (tensorXCheck C1 C2 (Sum.inl (a,q))) := by
  apply Prod.ext
  · funext u
    rcases u with ⟨a',b'⟩ | (⟨q',s⟩ | ⟨b',a'⟩)
    all_goals simp [xi, layerX, Xop, tensorXCheck, eAB, eQQ, eBA, Pi.single_apply, Prod.ext_iff,
      Finset.sum_apply, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq, ite_and] <;>
      try (split_ifs <;> simp_all)
  · simp [xi, layerX, Xop]

private theorem coupled_zeta_check (b : B1) (q : Q2) :
    zeta C1 C2 b q = Zop (tensorZCheck C1 C2 (Sum.inl (b,q))) := by
  apply Prod.ext
  · simp [zeta, layerZ, Zop]
  · funext u
    rcases u with ⟨a',b'⟩ | (⟨q',s⟩ | ⟨b',a'⟩)
    all_goals simp [zeta, layerZ, Zop, tensorZCheck, eAB, eQQ, eBA, Pi.single_apply, Prod.ext_iff,
      Finset.sum_apply, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq, ite_and] <;>
      try (split_ifs <;> simp_all)

private theorem coupled_x_z_comm (x : XChecks A1 Q1 A2 Q2) (z : ZChecks Q1 B1 Q2 B2) :
    symp (Xop (tensorXCheck C1 C2 x)) (Zop (tensorZCheck C1 C2 z)) = 0 := by
  rcases x with ⟨a,q⟩ | ⟨q,a⟩ <;> rcases z with ⟨b,s⟩ | ⟨s,b⟩
  all_goals
    simp [symp, Xop, Zop, tensorXCheck, Fintype.sum_sum_type, Fintype.sum_prod_type, C1.comm,
      C2.comm, ite_mul, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.sum_ite_irrel]
    simp [tensorZCheck, ite_mul, mul_ite, Finset.sum_ite_irrel, C1.comm, C2.comm,
      Finset.sum_ite_eq', Finset.sum_ite_eq, mul_comm]
    all_goals exact CharTwo.add_self_eq_zero _
  
end CoupledLayerProduct

set_option maxHeartbeats 1200000

noncomputable section

namespace CoupledLayerProduct

open scoped BigOperators

private def switchPairing {Ω : Type*} [Fintype Ω] (P : Pauli Ω) :
    Pauli Ω →ₗ[ZMod 2] ZMod 2 where
  toFun Q := symp Q P
  map_add' Q R := symp_add_left Q R P
  map_smul' a Q := symp_smul_left a Q P

private theorem switch_span_comm {Ω : Type*} [Fintype Ω] {M W : Set (Pauli Ω)}
    (hW : ∀ w ∈ W, ∀ m ∈ M, symp w m = 0)
    {w : Pauli Ω} (hw : w ∈ Submodule.span (ZMod 2) W) {m : Pauli Ω} (hm : m ∈ M) :
    symp w m = 0 := by
  have hi : Submodule.span (ZMod 2) W ≤ LinearMap.ker (switchPairing m) :=
    Submodule.span_le.mpr (fun a ha => hW a ha m hm)
  exact hi hw

private theorem switch_core
    {Ω Aa Bb Q A B : Type*} [Fintype Ω] [Fintype Aa] [Fintype Bb] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (a : Q → A → Pauli Ω) (b : Q → B → Pauli Ω)
    (X : Aa → B → Pauli Ω) (Z : Bb → A → Pauli Ω)
    (hX : Aa → Q → ZMod 2) (hZ : Bb → Q → ZMod 2)
    (W : Set (Pauli Ω)) (S : Submodule (ZMod 2) (Pauli Ω))
    (Xcomp : ∀ i j q r, symp (X i j) (a q r) = 0)
    (Zcomp : ∀ i j q r, symp (Z i j) (b q r) = 0)
    (Xmatch : ∀ i j q r, symp (X i j) (b q r) = if j = r then hX i q else 0)
    (Zmatch : ∀ i j q r, symp (Z i j) (a q r) = if j = r then hZ i q else 0)
    (hW : ∀ w ∈ W, ∀ m ∈ Set.range (fun p : Q × A => a p.1 p.2) ∪
        Set.range (fun p : Q × B => b p.1 p.2), symp w m = 0)
    (hM : ∀ m ∈ Set.range (fun p : Q × A => a p.1 p.2) ∪ Set.range (fun p : Q × B => b p.1 p.2),
        ∀ m' ∈ Set.range (fun p : Q × A => a p.1 p.2) ∪ Set.range (fun p : Q × B => b p.1 p.2),
          symp m m' = 0) :
    let M := Set.range (fun p : Q × A => a p.1 p.2) ∪ Set.range (fun p : Q × B => b p.1 p.2)
    let T := Submodule.span (ZMod 2) M
    let U := Submodule.span (ZMod 2)
      (W ∪ Set.range (fun p : Aa × B => X p.1 p.2) ∪ Set.range (fun p : Bb × A => Z p.1 p.2))
    let MX := {P | ∃ (f : Aa → ZMod 2) (j : B), (∀ q, ∑ i, f i * hX i q = 0) ∧
      P = ∑ i, f i • X i j}
    let MZ := {P | ∃ (f : Bb → ZMod 2) (j : A), (∀ q, ∑ i, f i * hZ i q = 0) ∧
      P = ∑ i, f i • Z i j}
    U ≤ S → S ≤ U ⊔ T →
    codeSwitch S M = Submodule.span (ZMod 2) (M ∪ W ∪ MX ∪ MZ) := by
  classical
  dsimp only
  intro hU hS
  let M := Set.range (fun p : Q × A => a p.1 p.2) ∪ Set.range (fun p : Q × B => b p.1 p.2)
  let T := Submodule.span (ZMod 2) M
  let L := Submodule.span (ZMod 2) W
  let AX := Submodule.span (ZMod 2) (Set.range (fun p : Aa × B => X p.1 p.2))
  let AZ := Submodule.span (ZMod 2) (Set.range (fun p : Bb × A => Z p.1 p.2))
  let MX := {P | ∃ (f : Aa → ZMod 2) (j : B), (∀ q, ∑ i, f i * hX i q = 0) ∧
    P = ∑ i, f i • X i j}
  let MZ := {P | ∃ (f : Bb → ZMod 2) (j : A), (∀ q, ∑ i, f i * hZ i q = 0) ∧
    P = ∑ i, f i • Z i j}
  let R := Submodule.span (ZMod 2) (M ∪ W ∪ MX ∪ MZ)
  change codeSwitch S M = R
  have hu : L ⊔ AX ⊔ AZ ≤ S := by
    simpa only [L, AX, AZ, Submodule.span_union] using hU
  have hs : S ≤ (L ⊔ AX ⊔ AZ) ⊔ T := by
    simpa only [L, AX, AZ, Submodule.span_union, T, M] using hS
  have ha (q : Q) (j : A) : a q j ∈ M := Or.inl ⟨(q,j),rfl⟩
  have hb (q : Q) (j : B) : b q j ∈ M := Or.inr ⟨(q,j),rfl⟩
  have hXP (f : Aa × B → ZMod 2) (q : Q) (j : B) :
      symp (∑ p : Aa × B, f p • X p.1 p.2) (b q j) = ∑ i, f (i,j) * hX i q := by
    change switchPairing (b q j) _ = _
    simp only [map_sum, map_smul, switchPairing, LinearMap.coe_mk, AddHom.coe_mk,
      smul_eq_mul, Xmatch, Fintype.sum_prod_type, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hZP (f : Bb × A → ZMod 2) (q : Q) (j : A) :
      symp (∑ p : Bb × A, f p • Z p.1 p.2) (a q j) = ∑ i, f (i,j) * hZ i q := by
    change switchPairing (a q j) _ = _
    simp only [map_sum, map_smul, switchPairing, LinearMap.coe_mk, AddHom.coe_mk,
      smul_eq_mul, Zmatch, Fintype.sum_prod_type, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hXA (f : Aa × B → ZMod 2) (q : Q) (j : A) :
      symp (∑ p : Aa × B, f p • X p.1 p.2) (a q j) = 0 := by
    change switchPairing (a q j) _ = _
    simp [Xcomp, switchPairing, map_sum, map_smul]
  have hZB (f : Bb × A → ZMod 2) (q : Q) (j : B) :
      symp (∑ p : Bb × A, f p • Z p.1 p.2) (b q j) = 0 := by
    change switchPairing (b q j) _ = _
    simp [Zcomp, switchPairing, map_sum, map_smul]
  have htR : T ≤ R := Submodule.span_mono fun _ h => Or.inl (Or.inl (Or.inl h))
  have hLR : L ≤ R := Submodule.span_mono fun _ h => Or.inl (Or.inl (Or.inr h))
  rw [codeSwitch]
  apply le_antisymm
  · refine sup_le htR ?_
    intro s h
    change s ∈ S ∧ ∀ m ∈ M, symp s m = 0 at h
    obtain ⟨u,hu',t,ht,rfl⟩ := Submodule.mem_sup.mp (hs h.1)
    obtain ⟨ux,hux,uz,huz,rfl⟩ := Submodule.mem_sup.mp hu'
    obtain ⟨w,hw,x,hx,rfl⟩ := Submodule.mem_sup.mp hux
    change x ∈ Submodule.span (ZMod 2) (Set.range (fun p : Aa × B => X p.1 p.2)) at hx
    change uz ∈ Submodule.span (ZMod 2) (Set.range (fun p : Bb × A => Z p.1 p.2)) at huz
    obtain ⟨f,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hx
    obtain ⟨g,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp huz
    have hf (q : Q) (j : B) : ∑ i, f (i,j) * hX i q = 0 := by
      have he := h.2 _ (hb q j)
      simpa only [symp_add_left, switch_span_comm hW hw (hb q j),
        switch_span_comm hM ht (hb q j), hXP, hZB, zero_add, add_zero] using he
    have hg (q : Q) (j : A) : ∑ i, g (i,j) * hZ i q = 0 := by
      have he := h.2 _ (ha q j)
      simpa only [symp_add_left, switch_span_comm hW hw (ha q j),
        switch_span_comm hM ht (ha q j), hZP, hXA, zero_add, add_zero] using he
    refine R.add_mem (R.add_mem (R.add_mem (hLR hw) ?_) ?_) (htR ht)
    · rw [Fintype.sum_prod_type, Finset.sum_comm]
      exact R.sum_mem fun j _ => Submodule.subset_span (Or.inl (Or.inr ⟨fun i => f (i,j), j, fun q => hf q j, rfl⟩))
    · rw [Fintype.sum_prod_type, Finset.sum_comm]
      exact R.sum_mem fun j _ => Submodule.subset_span (Or.inr ⟨fun i => g (i,j), j, fun q => hg q j, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro P (((hm | hw) | hx) | hz)
    · exact Submodule.mem_sup_left (Submodule.subset_span hm)
    · apply Submodule.mem_sup_right
      exact ⟨hu (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span hw))), hW P hw⟩
    · obtain ⟨f,j,hf,rfl⟩ := hx
      apply Submodule.mem_sup_right
      refine ⟨hu (Submodule.mem_sup_left (Submodule.mem_sup_right (AX.sum_mem fun i _ =>
        AX.smul_mem _ (Submodule.subset_span ⟨(i,j),rfl⟩)))), ?_⟩
      intro P hP
      rcases hP with ⟨⟨q,r⟩,rfl⟩ | ⟨⟨q,r⟩,rfl⟩
      · change switchPairing (a q r) _ = _
        simp [map_sum, map_smul, switchPairing, Xcomp]
      · change switchPairing (b q r) _ = _
        by_cases he : j = r
        · simpa [map_sum, map_smul, switchPairing, Xmatch, he] using hf q
        · simp [map_sum, map_smul, switchPairing, Xmatch, he]
    · obtain ⟨f,j,hf,rfl⟩ := hz
      apply Submodule.mem_sup_right
      refine ⟨hu (Submodule.mem_sup_right (AZ.sum_mem fun i _ =>
        AZ.smul_mem _ (Submodule.subset_span ⟨(i,j),rfl⟩))), ?_⟩
      intro P hP
      rcases hP with ⟨⟨q,r⟩,rfl⟩ | ⟨⟨q,r⟩,rfl⟩
      · change switchPairing (a q r) _ = _
        by_cases he : j = r
        · simpa [map_sum, map_smul, switchPairing, Zmatch, he] using hf q
        · simp [map_sum, map_smul, switchPairing, Zmatch, he]
      · change switchPairing (b q r) _ = _
        simp [map_sum, map_smul, switchPairing, Zcomp]

end CoupledLayerProduct

namespace CoupledLayerProduct

open scoped BigOperators

variable {A1 Q1 B1 A2 Q2 B2 : Type*}
  [Fintype A1] [Fintype Q1] [Fintype B1] [Fintype A2] [Fintype Q2] [Fintype B2]
  [DecidableEq A1] [DecidableEq Q1] [DecidableEq B1]
  [DecidableEq A2] [DecidableEq Q2] [DecidableEq B2]
  (C1 : CSSCode A1 Q1 B1) (C2 : CSSCode A2 Q2 B2)

private def concatVec {Q R : Type*} (v : Q → ZMod 2) (w : R → ZMod 2) :
    Q × R → ZMod 2 := fun p => v p.1 * w p.2

private theorem concat_cross {Q R : Type*} [Fintype Q] [Fintype R]
    (v v' : Q → ZMod 2) (w w' : R → ZMod 2) :
    symp (Xop (concatVec v w)) (Zop (concatVec v' w')) =
       (∑ i, v i * v' i) * ∑ j, w j * w' j := by
  simp only [symp, Xop, Zop, Pi.zero_apply, mul_zero, zero_add, concatVec, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem concat_outerX (a : A1) (q : Q2) :
    outerX C1 C2 a q = Xop (concatVec (C1.hX a) (Pi.single q 1)) := by
  apply Prod.ext
  · funext ⟨p,r⟩
    simp [outerX, Xop, concatVec, Pi.single_apply, Finset.sum_apply, Prod.ext_iff,
      ite_and, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']
  · rfl

private theorem concat_outerZ (b : B1) (q : Q2) :
    outerZ C1 C2 b q = Zop (concatVec (C1.hZ b) (Pi.single q 1)) := by
  apply Prod.ext
  · rfl
  · funext ⟨p,r⟩
    simp [outerZ, Zop, concatVec, Pi.single_apply, Finset.sum_apply, Prod.ext_iff,
      ite_and, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']

private theorem concat_innerX (x : Q1 → ZMod 2) (a : A2) :
    innerX C1 C2 x a = Xop (concatVec x (C2.hX a)) := by
  apply Prod.ext
  · funext ⟨p,r⟩
    simp [innerX, Xop, concatVec, Pi.single_apply, Finset.sum_apply, Prod.ext_iff,
      ite_and, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq', mul_comm]
  · rfl

private theorem concat_innerZ (z : Q1 → ZMod 2) (b : B2) :
    innerZ C1 C2 z b = Zop (concatVec z (C2.hZ b)) := by
  apply Prod.ext
  · rfl
  · funext ⟨p,r⟩
    simp [innerZ, Zop, concatVec, Pi.single_apply, Finset.sum_apply, Prod.ext_iff,
      ite_and, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq', mul_comm]

private theorem concat_commutes
    (P : Pauli (Q1 × Q2)) (hP : P ∈ concatGens C1 C2)
    (R : Pauli (Q1 × Q2)) (hR : R ∈ concatGens C1 C2) : symp P R = 0 := by
  have hcomm (v w : Pauli (Q1 × Q2)) : symp v w = symp w v := by
    unfold symp
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rcases hP with (((⟨⟨a,q⟩,rfl⟩ | ⟨⟨b,q⟩,rfl⟩) | ⟨x,a,hx,rfl⟩) | ⟨z,b,hz,rfl⟩) <;>
    rcases hR with (((⟨⟨a',r⟩,rfl⟩ | ⟨⟨b',r⟩,rfl⟩) | ⟨x',a',hx',rfl⟩) | ⟨z',b',hz',rfl⟩) <;>
    (try dsimp only) <;>
    simp only [concat_outerX, concat_outerZ, concat_innerX, concat_innerZ]
  all_goals first
    | (simp [symp, Xop, Zop]; done)
    | rw [concat_cross]; first
      | rw [C1.comm, zero_mul]
      | rw [hz', zero_mul]
      | rw [C2.comm, mul_zero]
      | rw [show (∑ q, x q * C1.hZ b' q) = 0 by simpa only [mul_comm] using hx b', zero_mul]
    | rw [hcomm, concat_cross]; first
      | rw [C1.comm, zero_mul]
      | rw [hz, zero_mul]
      | rw [C2.comm, mul_zero]
      | rw [show (∑ q, x' q * C1.hZ b q) = 0 by simpa only [mul_comm] using hx' b, zero_mul]

private theorem concat_embeddedX (a : A1) (q : Q2) :
    embedLayer C1 C2 (outerX C1 C2 a q) = layerX C1 C2 a q := by
  rw [concat_outerX]
  apply Prod.ext
  · funext u
    rcases u with ⟨a',b'⟩ | (⟨q',r⟩ | ⟨b',a'⟩)
    all_goals simp [embedLayer, Xop, concatVec, layerX, eQQ, Pi.single_apply,
      Finset.sum_apply, Prod.ext_iff, ite_and, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']
  · funext u
    rcases u with ⟨a',b'⟩ | (⟨q',r⟩ | ⟨b',a'⟩) <;> rfl

private theorem concat_embeddedZ (b : B1) (q : Q2) :
    embedLayer C1 C2 (outerZ C1 C2 b q) = layerZ C1 C2 b q := by
  rw [concat_outerZ]
  apply Prod.ext
  · funext u
    rcases u with ⟨a',b'⟩ | (⟨q',r⟩ | ⟨b',a'⟩) <;> rfl
  · funext u
    rcases u with ⟨a',b'⟩ | (⟨q',r⟩ | ⟨b',a'⟩)
    all_goals simp [embedLayer, Zop, concatVec, layerZ, eQQ, Pi.single_apply,
      Finset.sum_apply, Prod.ext_iff, ite_and, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']

private theorem concat_sum_fst {Ω T : Type*} (s : Finset T) (f : T → Pauli Ω) :
  (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 :=
  map_sum (AddMonoidHom.fst (Ω → ZMod 2) (Ω → ZMod 2)) f s

private theorem concat_sum_snd {Ω T : Type*} (s : Finset T) (f : T → Pauli Ω) :
  (∑ i ∈ s, f i).2 = ∑ i ∈ s, (f i).2 :=
  map_sum (AddMonoidHom.snd (Ω → ZMod 2) (Ω → ZMod 2)) f s

private theorem concat_factorX (x : Q1 → ZMod 2) (a : A2) (hx : IsXLogical C1 x) :
    embedLayer C1 C2 (innerX C1 C2 x a) = ∑ q, x q • alpha C1 C2 q a := by
  rw [concat_innerX]
  simp_rw [coupled_alpha_check]
  apply Prod.ext
  · rw [concat_sum_fst]
    funext u
    rcases u with ⟨a',b'⟩ | (⟨q',r⟩ | ⟨b',a'⟩)
    all_goals simp [embedLayer, Xop, tensorXCheck, concatVec, Finset.sum_apply, mul_ite,
      Finset.sum_ite_eq, Finset.sum_ite_eq', hx, mul_comm]
    intro _
    symm
    simpa only [mul_comm] using hx b'
  · rw [concat_sum_snd]
    funext u
    rcases u with ⟨a',b'⟩ | (⟨q',r⟩ | ⟨b',a'⟩) <;>
      simp [embedLayer, Xop, Finset.sum_apply]

private theorem concat_factorZ (z : Q1 → ZMod 2) (b : B2) (hz : IsZLogical C1 z) :
    embedLayer C1 C2 (innerZ C1 C2 z b) = ∑ q, z q • beta C1 C2 q b := by
  rw [concat_innerZ]
  simp_rw [coupled_beta_check]
  apply Prod.ext
  · rw [concat_sum_fst]
    funext u
    rcases u with ⟨a',b'⟩ | (⟨q',r⟩ | ⟨b',a'⟩) <;>
      simp [embedLayer, Zop, Finset.sum_apply]
  · rw [concat_sum_snd]
    funext u
    rcases u with ⟨a',b'⟩ | (⟨q',r⟩ | ⟨b',a'⟩)
    all_goals simp [embedLayer, Zop, tensorZCheck, concatVec, Finset.sum_apply, mul_ite,
      Finset.sum_ite_eq, Finset.sum_ite_eq', hz, mul_comm]
    intro _
    symm
    simpa only [mul_comm] using hz a'

end CoupledLayerProduct

namespace CoupledLayerProduct

open scoped BigOperators

variable {A1 Q1 B1 A2 Q2 B2 : Type*}
  [Fintype A1] [Fintype Q1] [Fintype B1] [Fintype A2] [Fintype Q2] [Fintype B2]
  [DecidableEq A1] [DecidableEq Q1] [DecidableEq B1]
  [DecidableEq A2] [DecidableEq Q2] [DecidableEq B2]
  (C1 : CSSCode A1 Q1 B1) (C2 : CSSCode A2 Q2 B2)

private theorem concat_metaX_eq {Ω : Type*} [Fintype A1]
    (f : A1 → ZMod 2) (v : A1 → Ω → ZMod 2) :
    Xop (∑ i, f i • v i) = ∑ i, f i • Xop (v i) := by
  rw [coupled_Xsum]
  exact Finset.sum_congr rfl (fun i _ => by simp [Xop])

private theorem concat_metaZ_eq {Ω : Type*} [Fintype B1]
    (f : B1 → ZMod 2) (v : B1 → Ω → ZMod 2) :
    Zop (∑ i, f i • v i) = ∑ i, f i • Zop (v i) := by
  rw [coupled_Zsum]
  exact Finset.sum_congr rfl (fun i _ => by simp [Zop])

private theorem concat_ancX_alpha (a : A1) (b : B2) (q : Q1) (r : A2) :
    symp (Xop (eAB a b)) (alpha C1 C2 q r) = 0 := by
  rw [coupled_alpha_check]
  simp [symp, Xop]

private theorem concat_ancZ_beta (b : B1) (a : A2) (q : Q1) (r : B2) :
    symp (Zop (eBA b a)) (beta C1 C2 q r) = 0 := by
  rw [coupled_beta_check]
  simp [symp, Zop]

private theorem concat_ancX_beta (a : A1) (b : B2) (q : Q1) (r : B2) :
    symp (Xop (eAB a b)) (beta C1 C2 q r) = if b = r then C1.hX a q else 0 := by
  rw [coupled_beta_check]
  simp [symp, Xop, Zop, eAB, Pi.single_apply, tensorZCheck, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']

private theorem concat_ancZ_alpha (b : B1) (a : A2) (q : Q1) (r : A2) :
    symp (Zop (eBA b a)) (alpha C1 C2 q r) = if a = r then C1.hZ b q else 0 := by
  rw [coupled_alpha_check]
  simp [symp, Xop, Zop, eBA, Pi.single_apply, tensorXCheck, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']

private theorem concat_switch :
    codeSwitch (gaugedS0 C1 C2) (couplingSet C1 C2) =
      Submodule.span (ZMod 2)
        (Set.range (fun p : Q1 × A2 => alpha C1 C2 p.1 p.2) ∪
         Set.range (fun p : Q1 × B2 => beta C1 C2 p.1 p.2) ∪
         Set.range (fun p : A1 × Q2 => xi C1 C2 p.1 p.2) ∪
         Set.range (fun p : B1 × Q2 => zeta C1 C2 p.1 p.2) ∪
         {P | ∃ (r : A1 → ZMod 2) (b2 : B2), IsXMetacheck C1 r ∧ P = mu C1 C2 r b2} ∪
         {P | ∃ (m : B1 → ZMod 2) (a2 : A2), IsZMetacheck C1 m ∧ P = nu C1 C2 m a2}) := by
  classical
  let XS := Set.range fun p : A1 × Q2 => xi C1 C2 p.1 p.2
  let ZS := Set.range fun p : B1 × Q2 => zeta C1 C2 p.1 p.2
  let AS := Set.range fun p : A1 × B2 => Xop (eAB (Q1 := Q1) (Q2 := Q2) (B1 := B1) (A2 := A2) p.1 p.2)
  let BS := Set.range fun p : B1 × A2 => Zop (eBA (A1 := A1) (Q1 := Q1) (Q2 := Q2) (B2 := B2) p.1 p.2)
  let S := gaugedS0 C1 C2
  let T := Submodule.span (ZMod 2) (couplingSet C1 C2)
  let U := Submodule.span (ZMod 2) ((XS ∪ ZS) ∪ AS ∪ BS)
  have haS {P} (h : P ∈ AS) : P ∈ S := Submodule.subset_span (Or.inl (Or.inr h))
  have hbS {P} (h : P ∈ BS) : P ∈ S := Submodule.subset_span (Or.inr h)
  have hxS (a : A1) (q : Q2) : layerX C1 C2 a q ∈ S := by
    rw [← concat_embeddedX C1 C2]
    exact Submodule.subset_span (Or.inl (Or.inl ⟨_, Or.inl (Or.inl (Or.inl ⟨(a,q),rfl⟩)), rfl⟩))
  have hzS (b : B1) (q : Q2) : layerZ C1 C2 b q ∈ S := by
    rw [← concat_embeddedZ C1 C2]
    exact Submodule.subset_span (Or.inl (Or.inl ⟨_, Or.inl (Or.inl (Or.inr ⟨(b,q),rfl⟩)), rfl⟩))
  have hxanc (V : Submodule (ZMod 2) (Pauli (Qubits A1 Q1 B1 A2 Q2 B2)))
      (hV : ∀ P ∈ AS, P ∈ V) (a : A1) (q : Q2) :
      Xop (∑ b, C2.hZ b q • eAB a b) ∈ V := by
    rw [concat_metaX_eq (A1 := B2)]
    exact V.sum_mem (fun b _ => V.smul_mem _ (hV _ ⟨(a,b),rfl⟩))
  have hzanc (V : Submodule (ZMod 2) (Pauli (Qubits A1 Q1 B1 A2 Q2 B2)))
      (hV : ∀ P ∈ BS, P ∈ V) (b : B1) (q : Q2) :
      Zop (∑ a, C2.hX a q • eBA b a) ∈ V := by
    rw [concat_metaZ_eq (B1 := A2)]
    exact V.sum_mem (fun a _ => V.smul_mem _ (hV _ ⟨(b,a),rfl⟩))
  have hUS : U ≤ S := by
    apply Submodule.span_le.mpr
    rintro P (((⟨⟨a,q⟩,rfl⟩ | ⟨⟨b,q⟩,rfl⟩) | hA) | hB)
    · exact S.add_mem (hxS a q) (hxanc S (fun _ h => haS h) a q)
    · exact S.add_mem (hzS b q) (hzanc S (fun _ h => hbS h) b q)
    · exact haS hA
    · exact hbS hB
  have hSU : S ≤ U ⊔ T := by
    apply Submodule.span_le.mpr
    rintro P ((⟨R,hR,rfl⟩ | hA) | hB)
    · rcases hR with (((⟨⟨a,q⟩,rfl⟩ | ⟨⟨b,q⟩,rfl⟩) | ⟨x,a,hx,rfl⟩) | ⟨z,b,hz,rfl⟩)
      · dsimp only
        rw [concat_embeddedX]
        apply Submodule.mem_sup_left
        have hx0 : xi C1 C2 a q ∈ U := Submodule.subset_span (Or.inl (Or.inl (Or.inl ⟨(a,q),rfl⟩)))
        rw [xi] at hx0
        exact (U.add_mem_iff_left (hxanc U (fun _ h => Submodule.subset_span (Or.inl (Or.inr h))) a q)).mp hx0
      · dsimp only
        rw [concat_embeddedZ]
        apply Submodule.mem_sup_left
        have hz0 : zeta C1 C2 b q ∈ U := Submodule.subset_span (Or.inl (Or.inl (Or.inr ⟨(b,q),rfl⟩)))
        rw [zeta] at hz0
        exact (U.add_mem_iff_left (hzanc U (fun _ h => Submodule.subset_span (Or.inr h)) b q)).mp hz0
      · rw [concat_factorX _ _ _ _ hx]
        exact Submodule.mem_sup_right (T.sum_mem (fun q _ =>
          T.smul_mem _ (Submodule.subset_span (Or.inl ⟨(q,a),rfl⟩))))
      · rw [concat_factorZ _ _ _ _ hz]
        exact Submodule.mem_sup_right (T.sum_mem (fun q _ =>
          T.smul_mem _ (Submodule.subset_span (Or.inr ⟨(q,b),rfl⟩))))
    · exact Submodule.mem_sup_left (Submodule.subset_span (Or.inl (Or.inr hA)))
    · exact Submodule.mem_sup_left (Submodule.subset_span (Or.inr hB))
  have htensor := tensor_terms_form_product_code C1 C2
  have H := switch_core (alpha C1 C2) (beta C1 C2)
    (fun a b => Xop (eAB a b)) (fun b a => Zop (eBA b a)) C1.hX C1.hZ (XS ∪ ZS) S
    (concat_ancX_alpha C1 C2) (concat_ancZ_beta C1 C2)
    (concat_ancX_beta C1 C2) (concat_ancZ_alpha C1 C2)
    (fun w hw => (htensor.2.1 w hw).2) htensor.1 hUS hSU
  change codeSwitch S (Set.range (fun p : Q1 × A2 => alpha C1 C2 p.1 p.2) ∪
    Set.range (fun p : Q1 × B2 => beta C1 C2 p.1 p.2)) = _
  rw [H]
  apply congrArg (Submodule.span (ZMod 2))
  simp only [XS, ZS, Set.union_assoc, IsXMetacheck, IsZMetacheck, mu, nu, concat_metaX_eq, concat_metaZ_eq]

end CoupledLayerProduct

namespace CoupledLayerProduct

open scoped BigOperators

variable {A1 Q1 B1 A2 Q2 B2 : Type*}
  [Fintype A1] [Fintype Q1] [Fintype B1] [Fintype A2] [Fintype Q2] [Fintype B2]
  [DecidableEq A1] [DecidableEq Q1] [DecidableEq B1]
  [DecidableEq A2] [DecidableEq Q2] [DecidableEq B2]
  (C1 : CSSCode A1 Q1 B1) (C2 : CSSCode A2 Q2 B2)

private theorem concat_bool_ite {p : Prop} [Decidable p] (v : ZMod 2) :
    (if (if p then v else 0) ≠ 0 then (1 : ℕ) else 0) =
      if p then (if v ≠ 0 then 1 else 0) else 0 := by
  by_cases h : p <;> simp [h]

private theorem concat_weightX {Ω : Type*} [Fintype Ω] (v : Ω → ZMod 2) :
    weight (Xop v) = ∑ i, (if v i ≠ 0 then (1 : ℕ) else 0) := by
  unfold weight
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  simp [Xop]

private theorem concat_weightZ {Ω : Type*} [Fintype Ω] (v : Ω → ZMod 2) :
    weight (Zop v) = ∑ i, (if v i ≠ 0 then (1 : ℕ) else 0) := by
  unfold weight
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  simp [Zop]

private theorem concat_recount {Ω : Type*} [Fintype Ω] (v : Ω → ZMod 2) :
    (∑ i, (if v i = 0 then (0 : ℕ) else 1)) = (Finset.univ.filter (fun i => v i ≠ 0)).card := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  simp

private theorem concat_weights (w : ℕ) (h1 : HasWeightAtMost C1 w) (h2 : HasWeightAtMost C2 w) :
      (∀ q1 a2, weight (alpha C1 C2 q1 a2) ≤ 2 * w) ∧
      (∀ q1 b2, weight (beta C1 C2 q1 b2) ≤ 2 * w) ∧
      (∀ a1 q2, weight (xi C1 C2 a1 q2) ≤ 2 * w) ∧
      (∀ b1 q2, weight (zeta C1 C2 b1 q2) ≤ 2 * w) := by
  rcases h1 with ⟨h1x,h1z,h1qx,h1qz⟩
  rcases h2 with ⟨h2x,h2z,h2qx,h2qz⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q a
    rw [coupled_alpha_check, concat_weightX]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, tensorXCheck, concat_bool_ite]
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
    rw [concat_recount (C2.hX a), concat_recount (fun b => C1.hZ b q)]
    have hh1 := h1qz q
    have hh2 := h2x a
    omega
  · intro q b
    rw [coupled_beta_check, concat_weightZ]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, tensorZCheck, concat_bool_ite]
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
    rw [concat_recount (fun a => C1.hX a q), concat_recount (C2.hZ b)]
    have hh1 := h1qx q
    have hh2 := h2z b
    omega
  · intro a q
    rw [coupled_xi_check, concat_weightX]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, tensorXCheck, concat_bool_ite]
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
    rw [concat_recount (fun b => C2.hZ b q), concat_recount (C1.hX a)]
    have hh1 := h1x a
    have hh2 := h2qz q
    omega
  · intro b q
    rw [coupled_zeta_check, concat_weightZ]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, tensorZCheck, concat_bool_ite]
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
    rw [concat_recount (C1.hZ b), concat_recount (fun a => C2.hX a q)]
    have hh1 := h1z b
    have hh2 := h2qx q
    omega

end CoupledLayerProduct

namespace CoupledLayerProduct

/-- **The tensor product code gauges the large-weight stabilizers of the concatenated code**
(arXiv:2603.08711v2, main text p. 3, PDF 3; Supplementary Material Sec. V A, SM p. 19, PDF 24;
abstract, PDF 1).

For finite CSS codes `CSS1` (outer) and `CSS2` (inner):
* (a) the generators `S_outer,1 ∪ S_inner,2` of the concatenated code pairwise commute;
* (b) each inner stabilizer is the product of local terms: for `x ∈ L_X,1`,
  `∏_{q2 ∈ a2} X(x)^(q2) = ∏_{q1} α(q1, a2)^{x_{q1}}`, and for `z ∈ L_Z,1`,
  `∏_{q2 ∈ b2} Z(z)^(q2) = ∏_{q1} β(q1, b2)^{z_{q1}}`;
* (c) gauging `S_inner,2` (adding the ancilla stabilizers and code switching with all `α, β`)
  gives exactly `span{α, β, ξ, ζ, μ, ν}`, the tensor product code together with the metacheck
  terms of `CSS1`;
* (d) if `CSS1` and `CSS2` have weight at most `w`, every `α, β, ξ, ζ` acts on at most `2w`
  qubits. -/
theorem _root_.solution
    {A1 Q1 B1 A2 Q2 B2 : Type*}
    [Fintype A1] [Fintype Q1] [Fintype B1] [Fintype A2] [Fintype Q2] [Fintype B2]
    [DecidableEq A1] [DecidableEq Q1] [DecidableEq B1]
    [DecidableEq A2] [DecidableEq Q2] [DecidableEq B2]
    (C1 : CSSCode A1 Q1 B1) (C2 : CSSCode A2 Q2 B2) :
    -- (a) the concatenated code's stabilizers commute
    (∀ P ∈ concatGens C1 C2, ∀ P' ∈ concatGens C1 C2, symp P P' = 0) ∧
    -- (b) inner stabilizers are products of α (resp. β)
    (∀ (x : Q1 → ZMod 2) (a2 : A2), IsXLogical C1 x →
      embedLayer C1 C2 (innerX C1 C2 x a2) = ∑ q1, x q1 • alpha C1 C2 q1 a2) ∧
    (∀ (z : Q1 → ZMod 2) (b2 : B2), IsZLogical C1 z →
      embedLayer C1 C2 (innerZ C1 C2 z b2) = ∑ q1, z q1 • beta C1 C2 q1 b2) ∧
    -- (c) gauging gives the coupled-layer group
    codeSwitch (gaugedS0 C1 C2) (couplingSet C1 C2) =
      Submodule.span (ZMod 2)
        (Set.range (fun p : Q1 × A2 => alpha C1 C2 p.1 p.2) ∪
         Set.range (fun p : Q1 × B2 => beta C1 C2 p.1 p.2) ∪
         Set.range (fun p : A1 × Q2 => xi C1 C2 p.1 p.2) ∪
         Set.range (fun p : B1 × Q2 => zeta C1 C2 p.1 p.2) ∪
         {P | ∃ (r : A1 → ZMod 2) (b2 : B2), IsXMetacheck C1 r ∧ P = mu C1 C2 r b2} ∪
         {P | ∃ (m : B1 → ZMod 2) (a2 : A2), IsZMetacheck C1 m ∧ P = nu C1 C2 m a2}) ∧
    -- (d) qLDPC: the generators of the product code have bounded weight
    (∀ w : ℕ, HasWeightAtMost C1 w → HasWeightAtMost C2 w →
      (∀ q1 a2, weight (alpha C1 C2 q1 a2) ≤ 2 * w) ∧
      (∀ q1 b2, weight (beta C1 C2 q1 b2) ≤ 2 * w) ∧
      (∀ a1 q2, weight (xi C1 C2 a1 q2) ≤ 2 * w) ∧
      (∀ b1 q2, weight (zeta C1 C2 b1 q2) ≤ 2 * w)) := by
  exact ⟨concat_commutes C1 C2, concat_factorX C1 C2, concat_factorZ C1 C2,
    concat_switch C1 C2, concat_weights C1 C2⟩

end CoupledLayerProduct
