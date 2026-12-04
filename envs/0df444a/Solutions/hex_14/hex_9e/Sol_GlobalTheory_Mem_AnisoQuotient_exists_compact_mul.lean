-- Prove2me | solution 1 for GlobalTheory.Mem.AnisoQuotient.exists_compact_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:15:48.871101+00:00
-- url     : https://prove2.me/submissions/d249d60f-5d11-49ac-9252-37daf806fa82

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_47.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteClassSetHermitianUnitaryOpenLevel
import Definitions.hex_60.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundedUnitary
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.AnisoQuotient
namespace GlobalTheory.Mem.AnisoQuotient
theorem _root_.solution {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] {n : ℕ}
    {C : Set A} (hC : IsCompact C) {𝓒 : Set (Matrix (Fin n) (Fin n) A)} (h𝓒 : 𝓒.Finite) :
    ∃ C' : Set A, IsCompact C' ∧ ∀ M ∈ 𝓒, ∀ P Q : Matrix (Fin n) (Fin n) A, (∀ a b, P a b ∈ C) → (∀ a b, Q a b ∈ C) →
      ∀ a b, (P * M * Q) a b ∈ C' := by
  let S : Set (Matrix (Fin n) (Fin n) A) := Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => C
  have hS : IsCompact S := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hC
  refine ⟨⋃ M ∈ 𝓒, ⋃ a, ⋃ b, (fun p : Matrix (Fin n) (Fin n) A × Matrix (Fin n) (Fin n) A => (p.1 * M * p.2) a b) ''
    (S ×ˢ S), h𝓒.isCompact_biUnion fun M _ => isCompact_iUnion fun a => isCompact_iUnion fun b => (hS.prod hS).image
      (((continuous_fst.matrix_mul continuous_const).matrix_mul continuous_snd).matrix_elem a b),
    fun M hM P Q hP hQ a b => ?_⟩
  exact Set.mem_iUnion₂.2 ⟨M, hM, Set.mem_iUnion₂.2 ⟨a, b, (P, Q), ⟨fun a _ b _ => hP a b, fun a _ b _ => hQ a b⟩, rfl⟩⟩
end GlobalTheory.Mem.AnisoQuotient
