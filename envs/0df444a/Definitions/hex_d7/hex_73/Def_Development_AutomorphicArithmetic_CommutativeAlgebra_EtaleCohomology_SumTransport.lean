-- Prove2me | Definitions.hex_d7.hex_73.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_SumTransport
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_SumTransport
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T20:49:07.820446+00:00
-- url     : https://prove2.me/theorems/d773611c-3abe-53aa-9924-b8ec2b874cc9
-- title:
--   Sum Transport
-- statement:
--   Definitions and structural lemmas for Sum Transport, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/SumTransport.lean

import Definitions.hex_ae.hex_30.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_AddIff
import Definitions.hex_bf.hex_f4.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_EvalExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace UpperTheory.Ru.crystallineComparison
variable {C : Type 1} [Category.{0} C]
lemma sec_nat {P : C ⥤ Type} {K : Coef C} (c : Sec P K) {A B : C} (φ : A ⟶ B)
    (y : P.obj A) : (K.map φ).hom (c.1 A y) = c.1 B (P.map φ y) :=
  c.2 φ y
lemma sum_transport {Q : C ⥤ Type} {K : Coef C} (c : Sec Q K) {I : Type} [Fintype I]
    (g : I → (Q ⟶ Q)) {A B : C} (φ : A ⟶ B) (w : Q.obj A) :
    (K.map φ).hom (∑ i, c.1 A ((g i).app A w)) =
      ((Finset.univ.val.map fun i => (g i).app B (Q.map φ w)).map (c.1 B)).sum := by
  rw [map_sum, Multiset.map_map]
  change _ = ∑ i, c.1 B ((g i).app B (Q.map φ w))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sec_nat c φ, FunctorToTypes.naturality]
lemma avg_indep (Pa : Parts C) {K : Coef C} (hK : Pa.Add K) {Q P : C ⥤ Type} {p : Q ⟶ P}
    {I : Type} [Fintype I] {g : I → (Q ⟶ Q)} (h : Pa.LocTrans p g) (c : Sec Q K) {A : C}
    {w w' : Q.obj A} (hw : p.app A w = p.app A w') :
    ∑ i, c.1 A ((g i).app A w) = ∑ i, c.1 A ((g i).app A w') := by
  obtain ⟨S, hS, hm⟩ := h.2.2 A w w' hw
  apply (hK A S hS).1
  funext s
  change (K.map (S.f s)).hom _ = (K.map (S.f s)).hom _
  rw [sum_transport, sum_transport, hm s]
def lift (Pa : Parts C) {Q P : C ⥤ Type} {p : Q ⟶ P} {I : Type} [Fintype I]
    {g : I → (Q ⟶ Q)} (h : Pa.LocTrans p g) (A : C) (y : P.obj A) : Q.obj A :=
  Classical.choose ((show ∀ A, Function.Surjective (p.app A) from h.2.1) A y)
lemma lift_spec (Pa : Parts C) {Q P : C ⥤ Type} {p : Q ⟶ P} {I : Type} [Fintype I]
    {g : I → (Q ⟶ Q)} (h : Pa.LocTrans p g) (A : C) (y : P.obj A) :
    p.app A (lift Pa h A y) = y :=
  Classical.choose_spec ((show ∀ A, Function.Surjective (p.app A) from h.2.1) A y)
def avg (Pa : Parts C) {K : Coef C} (hK : Pa.Add K) {Q P : C ⥤ Type} {p : Q ⟶ P}
    {I : Type} [Fintype I] {g : I → (Q ⟶ Q)} (h : Pa.LocTrans p g) (c : Sec Q K) : Sec P K :=
  ⟨fun A y => ∑ i, c.1 A ((g i).app A (lift Pa h A y)), by
    intro A B φ y
    have hw : p.app B (Q.map φ (lift Pa h A y)) = p.app B (lift Pa h B (P.map φ y)) := by
      rw [lift_spec, FunctorToTypes.naturality, lift_spec]
    change (K.map φ).hom (∑ i, c.1 A ((g i).app A (lift Pa h A y))) =
      ∑ i, c.1 B ((g i).app B (lift Pa h B (P.map φ y)))
    rw [← avg_indep Pa hK h c hw, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sec_nat c φ, FunctorToTypes.naturality]⟩
end UpperTheory.Ru.crystallineComparison


