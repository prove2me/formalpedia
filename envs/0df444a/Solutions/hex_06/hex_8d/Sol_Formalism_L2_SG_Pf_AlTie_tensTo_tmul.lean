-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AlTie.tensTo_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:29:14.834183+00:00
-- url     : https://prove2.me/submissions/9f615f57-6699-4d1b-9adf-3069cd910743

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_a6.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_AFTransport
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Definitions.hex_b9.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTiePl
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AlTie
open NumberField IsDedekindDomain
open scoped TensorProduct
variable {F E F' E' : Type} [Field F] [NumberField F] [Field F'] [NumberField F'] [CommRing E] [Algebra F E]
  [CommRing E'] [Algebra F' E'] (j : F ≃+* F') (k : E ≃+* E')
  (hjk : ∀ a : F, k (algebraMap F E a) = algebraMap F' E' (j a)) (v : HeightOneSpectrum (𝓞 F))
namespace Formalism.L2.SG.Pf.AlTie
theorem _root_.solution (a : v.adicCompletion F) (e : E) :
    tensTo j k hjk v (a ⊗ₜ e) = compEquiv j v a ⊗ₜ k e := by
  letI : Algebra F ((mapPl j v).adicCompletion F' ⊗[F'] E') :=
    ((algebraMap F' ((mapPl j v).adicCompletion F' ⊗[F'] E')).comp j.toRingHom).toAlgebra
  unfold tensTo
  erw [Algebra.TensorProduct.productMap_apply_tmul]
  show (compEquiv j v a ⊗ₜ[F'] (1 : E')) * ((1 : (mapPl j v).adicCompletion F') ⊗ₜ[F'] k e) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
end Formalism.L2.SG.Pf.AlTie
