-- Prove2me | solution 1 for P2M_Formalism_MainNotions_WachCoordinates_N__stable_ae5e00ce1a27
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:16:16.229303+00:00
-- url     : https://prove2.me/submissions/a4cdd43e-8c05-4f1a-ae3b-11a0c75bf49a

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_2f.hex_2f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcIffLocalOfAdmissible
import Definitions.hex_1b.hex_7f.Def_Formalism_TruncatedSeriesCounting_EtaDeterminantPolynomialIdentities
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_8d.hex_43.Def_Formalism_DistinguishedUnitIdeals_DescentLemmasAllHold
import Definitions.hex_e5.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_BoundedNumeratorPowerSummability
import Theorems.hex_ba.hex_b3.Thm_P2M_Formalism_MainNotions_WachCoordinates__D_smulA_f04494b12ada

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.WachCoordinates
theorem _root_.solution (T : LocLat G Qp LL O) (g : W.Gam) (u : LetA O n) (hu : u ∈ W.AΔ)
    (y : W.DD T) (hy : y ∈ W.NΔ T) : u • W.γD T g y ∈ W.NΔ T := by
  refine ⟨(W.N T).smul_mem _ (W.N_Γ T g y hy.1), fun δ hδ => ?_⟩
  rw [γD_smulA, hu δ hδ, ← W.γD_mul, mul_comm, W.γD_mul, hy.2 δ hδ]
end Formalism.MainNotions.WachCoordinates
