-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LevGap.latS_of_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:52:14.615157+00:00
-- url     : https://prove2.me/submissions/4edfd853-4167-4cfd-b084-daae42f23d12

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_ed.hex_8e.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabfin
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_6f.hex_b3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapTop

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
variable (v : HeightOneSpectrum (𝓞 F))
namespace Formalism.MainNotions.Gaps.LevGap
theorem _root_.solution (Λ : Submodule (𝓞 E) (n → E)) (N : ℕ)
    (hN : ∀ j, (N : E) • (Pi.single j 1 : n → E) ∈ Λ) (z : n → E ⊗[F] v.adicCompletion F)
    (hz : ∀ i, z i ∈ intV E v) :
    (N : E ⊗[F] v.adicCompletion F) • z ∈ latS (F := F) (v.adicCompletion F) (intV E v) Λ := by
  have h : (N : E ⊗[F] v.adicCompletion F) • z = ∑ j, (⟨z j, hz j⟩ : intV E v) •
      (fun i => inclE (F := F) (v.adicCompletion F) (((N : E) • (Pi.single j 1 : n → E)) i)) := by
    ext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · show (N : E ⊗[F] v.adicCompletion F) * z i =
        z i * inclE (F := F) (v.adicCompletion F) (((N : E) • (Pi.single i 1 : n → E)) i)
      rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, map_natCast, mul_comm]
    · intro j _ hj
      show z j * inclE (F := F) (v.adicCompletion F) (((N : E) • (Pi.single j 1 : n → E)) i) = 0
      rw [Pi.smul_apply, Pi.single_eq_of_ne hj.symm, smul_zero, map_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [h]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hN j, rfl⟩)
end Formalism.MainNotions.Gaps.LevGap
