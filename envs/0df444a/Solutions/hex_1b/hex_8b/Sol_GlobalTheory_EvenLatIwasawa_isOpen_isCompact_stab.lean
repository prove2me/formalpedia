-- Prove2me | solution 1 for GlobalTheory.EvenLatIwasawa.isOpen_isCompact_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:06:58.165413+00:00
-- url     : https://prove2.me/submissions/3e567df4-e1b7-4445-ab4e-cfd76d85e491

import Mathlib
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_94.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenIsCompactStab
import Theorems.hex_e8.hex_31.Thm_P2M_GlobalTheory_EvenLatIwasawa_smul_mem__24ae9caf18c8

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open Formalism.UG
open GlobalTheory GlobalTheory.EvenLatIwasawa
variable {A : Type} [CommRing A] {n : ℕ} {σ : A →+* A} {J : Matrix (Fin n) (Fin n) A}
variable {R : Subring A} {L : Submodule R (Fin n → A)}
namespace GlobalTheory.EvenLatIwasawa
theorem _root_.solution [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] (hσ : Continuous σ)
    (hfg : L.FG) (hfull : ∀ v, ∃ c : Aˣ, c.1 • v ∈ L) (ho : IsOpen (L : Set (Fin n → A)))
    (hc : IsCompact (L : Set (Fin n → A))) :
    IsOpen ((stabGL L).subgroupOf (UJ σ J) : Set (UJ σ J)) ∧ IsCompact ((stabGL L).subgroupOf (UJ σ J) : Set (UJ σ J)) := by
  have hv : Continuous fun g : GL (Fin n) A => (g : Matrix (Fin n) (Fin n) A) := Units.continuous_val
  have hcl : IsClosed (UJ σ J : Set (GL (Fin n) A)) :=
    isClosed_eq (((hv.matrix_map hσ).matrix_transpose.matrix_mul continuous_const).matrix_mul hv) continuous_const
  have hopen : IsOpen ((stabGL L).subgroupOf (UJ σ J) : Set (UJ σ J)) := by
    obtain ⟨S, hS⟩ := hfg
    have hmap : ∀ M : Matrix (Fin n) (Fin n) A, (∀ v ∈ S, M *ᵥ v ∈ L) → ∀ v ∈ L, M *ᵥ v ∈ L := fun M hM v hv => by
      rw [← hS] at hv
      induction hv using Submodule.span_induction with
      | mem a ha => exact hM a ha
      | zero => rw [Matrix.mulVec_zero]; exact zero_mem _
      | add a b _ _ ha hb => rw [Matrix.mulVec_add]; exact add_mem ha hb
      | smul c a _ ha =>
        change M *ᵥ (c.1 • a) ∈ L
        rw [Matrix.mulVec_smul]; exact smul_mem' c.2 ha
    have hO : IsOpen {g : GL (Fin n) A | ∀ v ∈ S, g.1 *ᵥ v ∈ L} := by
      simp only [Set.setOf_forall]
      exact isOpen_biInter_finset fun v _ => ho.preimage (hv.matrix_mulVec continuous_const)
    convert (hO.inter (hO.preimage continuous_inv)).preimage (continuous_subtype_val (p := (· ∈ UJ σ J))) using 1
    ext g
    have hSL : ∀ v ∈ S, v ∈ L := fun v hv => hS ▸ Submodule.subset_span hv
    refine ⟨fun h => ⟨fun v hv => (h v).1 (hSL v hv), fun v hv => ((stabGL L).inv_mem h v).1 (hSL v hv)⟩,
      fun h v => ⟨hmap _ h.1 v, fun hv => ?_⟩⟩
    have : (g.1⁻¹).1 *ᵥ (g.1.1 *ᵥ v) ∈ L := hmap _ h.2 _ hv
    rwa [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at this
  refine ⟨hopen, ?_⟩
  choose c hcL using fun j => hfull (Pi.single j 1)
  let S : Set (Matrix (Fin n) (Fin n) A) := Set.pi Set.univ fun i => Set.pi Set.univ fun j =>
    (fun v : Fin n → A => ((c j)⁻¹).1 * v i) '' L
  have hS : IsCompact S := isCompact_univ_pi fun i => isCompact_univ_pi fun j =>
    hc.image (continuous_const.mul (continuous_apply i))
  have hmem : ∀ g ∈ stabGL L, g.1 ∈ S := fun g hg i _ j _ => ⟨_, (hg _).1 (hcL j), by
    simp [Matrix.mulVec_smul]⟩
  have hemb := (Units.isClosedEmbedding_embedProduct (α := Matrix (Fin n) (Fin n) A)).comp
    hcl.isClosedEmbedding_subtypeVal
  have hK : IsCompact (X := UJ σ J) _ := hemb.isCompact_preimage (hS.prod (hS.image MulOpposite.continuous_op))
  exact hK.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ hopen) fun h hh =>
    ⟨hmem _ hh, (h.1⁻¹).1, hmem _ ((stabGL L).inv_mem hh), rfl⟩
end GlobalTheory.EvenLatIwasawa
