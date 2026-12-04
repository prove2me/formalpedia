-- Prove2me | solution 1 for Formalism.L2.KerInert.IntegralOrthonormalChange.card_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:31:12.696642+00:00
-- url     : https://prove2.me/submissions/95352043-5c49-4a06-94d8-fb98c34c694e

import Definitions.hex_2e.hex_5b.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsBasis
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_28.hex_28.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_OrderOfSignGroupDvdTwo
import Definitions.hex_aa.hex_5a.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_CardTrivialFirstComponent
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_20.hex_e2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntRing
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Theorems.hex_b4.hex_83.Thm_Formalism_L2_KerInert_IntegralOrthonormalChange_smul_eq_K
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.FrobeniusOrbits
open Formalism.L2.KerInert.IntegralOrthonormalChange
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.KerInert.IntegralOrthonormalChange
theorem _root_.solution (D : D7) {N N' r r' : ℕ} {b : Fin r → Matrix (Fin N') (Fin N) D.host.E}
    {b' : Fin r' → Matrix (Fin N') (Fin N) D.host.E} (A : Fin r → Fin r' → D.host.E)
    (hAK : ∀ i j, A i j ∈ D.host.K) (hli : LinearIndependent D.host.K b') (hb' : ∀ j, b' j = ∑ i, A i j • b i) :
    r' ≤ r := by
  classical
  have hs : Set.range b' ≤ Submodule.span D.host.K (Set.range b) := by
    rintro _ ⟨j, rfl⟩
    rw [hb' j]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [smul_eq_K D (A i j) (hAK i j)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h := linearIndependent_le_span' b' hli (Set.range b) hs
  rw [Cardinal.mk_fintype, Fintype.card_fin] at h
  exact (Nat.cast_le.1 h).trans ((Fintype.card_range_le b).trans (Fintype.card_fin r).le)
end Formalism.L2.KerInert.IntegralOrthonormalChange
