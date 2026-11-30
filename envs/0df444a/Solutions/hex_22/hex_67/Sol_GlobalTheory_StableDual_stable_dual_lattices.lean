-- Prove2me | solution 1 for GlobalTheory.StableDual.stable_dual_lattices
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:00:43.5873+00:00
-- url     : https://prove2.me/submissions/b29bb93a-7b5e-44c0-87c0-90f1486777b7

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_f0.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefficientRingIntegersCompactAdicProperties
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_19.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsStableLatticeCompactGroupStatement
import Definitions.hex_bb.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualLatticeStableTwistedPairingStatement
import Definitions.hex_69.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMutuallyDualStableLattices
import Theorems.hex_60.hex_a8.Thm_GlobalTheory_StableDual_cyc_integral
import Theorems.hex_ac.hex_30.Thm_GlobalTheory_T_dualLattice_stable_twisted_pairing
import Theorems.hex_4c.hex_36.Thm_GlobalTheory_T_exists_stable_lattice_compact_group


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.StableDual
namespace GlobalTheory.StableDual
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (K : FinExt l) (LL : Type) [Field LL] [Algebra ℚ_[l] LL] [TopologicalSpace LL] (O : Type) [CommRing O] [Algebra O LL], GoodO (Qp := ℚ_[l]) LL O → ∀ (A A' : GRep ↥(GK K) ℚ_[l] LL O) (m : A.V →ₗ[LL] A'.V →ₗ[LL] LL), IsDual1 (P.PD K) A.ρ A'.ρ m → ∃ (LA : Lattice (O := O) A.ρ) (LA' : Lattice (O := O) A'.ρ), IsDualLat1 (P.PD K) LA LA' m ∧ IsDualLat1 (P.PD K) LA' LA m.flip := by
  intro l _ P K LL _ _ _ O _ _ hO A A' m hm
  haveI : FiniteDimensional ℚ_[l] K.1 := K.2
  haveI : CompactSpace ↥(GK K) :=
    isCompact_iff_compactSpace.1 (IntermediateField.fixingSubgroup_isClosed K.1).isCompact
  obtain ⟨LA⟩ := GlobalTheory.T.exists_stable_lattice_compact_group hO A
  obtain ⟨LA', h⟩ := GlobalTheory.T.dualLattice_stable_twisted_pairing l P K LL O hO A A' m LA hm (cyc_integral l P K LL O hO)
  exact ⟨LA, LA', h⟩
end GlobalTheory.StableDual
