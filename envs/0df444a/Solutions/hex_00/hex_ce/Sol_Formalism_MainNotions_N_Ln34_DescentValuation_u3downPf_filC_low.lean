-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.DescentValuation.u3downPf_filC_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:19:29.348426+00:00
-- url     : https://prove2.me/submissions/0f1d1ba4-8bdb-4910-8d66-e78d00f4bbcb

import Definitions.hex_83.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_UpPositionHypothesis
import Definitions.hex_0e.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UnivLinkPfA
import Definitions.hex_ea.hex_7c.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U3upPfFilCAnti
import Definitions.hex_99.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfPt
import Definitions.hex_a3.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U3downPfFildRConst
import Theorems.hex_1f.hex_3a.Thm_Formalism_MainNotions_N_Ln34_DescentValuation_u3downPf_fildR_const
import Theorems.hex_2a.hex_a2.Thm_Formalism_MainNotions_N_Ln34_u3upPf_FilC_anti


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.DescentValuation
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
open Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.UnivLinkPf
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.N.Ln34.DescentValuation
theorem _root_.solution (T : LocLat G Qp LL O) (τ : K →ₐ[Qp] LL) (m : ℤ)
    (hj : ∀ a, IsJumpV PD T.ρ τ a → m ≤ a) {a k : ℤ} (ha : a ≤ m) {z : T.V ⊗[Qp] BdR}
    (hz : z ∈ Formalism.MainNotions.DeltaInvariantLattices.FilC (PD := PD) T τ k) : z ∈ Formalism.MainNotions.DeltaInvariantLattices.FilC (PD := PD) T τ a := by
  have hc : Formalism.MainNotions.DeltaInvariantLattices.FilC (PD := PD) T τ a = Formalism.MainNotions.DeltaInvariantLattices.FilC (PD := PD) T τ m := by
    unfold Formalism.MainNotions.DeltaInvariantLattices.FilC
    rw [u3downPf_fildR_const T τ m hj a ha]
  rw [hc]
  rcases le_total k m with hkm | hkm
  · have hk : Formalism.MainNotions.DeltaInvariantLattices.FilC (PD := PD) T τ k = Formalism.MainNotions.DeltaInvariantLattices.FilC (PD := PD) T τ m := by
      unfold Formalism.MainNotions.DeltaInvariantLattices.FilC
      rw [u3downPf_fildR_const T τ m hj k hkm]
    rwa [← hk]
  · exact u3upPf_FilC_anti T τ hkm hz
end Formalism.MainNotions.N.Ln34.DescentValuation
