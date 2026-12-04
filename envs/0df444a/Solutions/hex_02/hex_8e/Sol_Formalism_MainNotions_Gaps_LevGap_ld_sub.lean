-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LevGap.ld_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:01:07.870646+00:00
-- url     : https://prove2.me/submissions/180ac1e3-1c72-413a-b82d-22c2f7d63598

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_ed.hex_8e.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabfin
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_6f.hex_b3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapTop
import Theorems.hex_58.hex_12.Thm_Formalism_MainNotions_Gaps_LevGap_cong_sub
import Theorems.hex_23.hex_dc.Thm_Formalism_MainNotions_Gaps_LevGap_isUnit_natCast
import Theorems.hex_06.hex_64.Thm_Formalism_MainNotions_Gaps_LevGap_lb_int
import Theorems.hex_59.hex_00.Thm_Formalism_MainNotions_Gaps_LevGap_T_smul_mem_local_dual_lattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LevGap
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct
open Formalism.MainNotions.Gaps.LG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
variable {k : ℕ} (P : Par F E k) (v : HeightOneSpectrum (𝓞 F))
namespace Formalism.MainNotions.Gaps.LevGap
theorem _root_.solution {d : ℕ} (hL : P.LbOK d) (hT : P.T ≠ 0) (N : ℕ)
    (hN : ∀ j, (N : E) • (Pi.single j 1 : Fin k → E) ∈ P.Lb)
    (g : GL (Fin k) (E ⊗[F] v.adicCompletion F)) (hg : CongAt v (N * P.T) g)
    {y : Fin k → E ⊗[F] v.adicCompletion F} (hy : y ∈ P.LdV v) :
    (g : Matrix (Fin k) (Fin k) (E ⊗[F] v.adicCompletion F)) *ᵥ y - y ∈ P.LbV v := by
  obtain ⟨z, hz, he⟩ := cong_sub v P.Lb N P.T hN (lb_int P) g hg (T_smul_mem_local_dual_lattice P v hL hy)
  have h : (P.T : E ⊗[F] v.adicCompletion F) •
      ((g : Matrix (Fin k) (Fin k) (E ⊗[F] v.adicCompletion F)) *ᵥ y - y) =
      (P.T : E ⊗[F] v.adicCompletion F) • z := by
    rw [smul_sub, ← Matrix.mulVec_smul, he]
  rw [(isUnit_natCast (E := E) v hT).smul_left_cancel.1 h]
  exact hz
end Formalism.MainNotions.Gaps.LevGap
