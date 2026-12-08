-- Prove2me | solution 3 for PI.LocMassTypW.WGramP.sigR_inclR
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:01:37.228383+00:00
-- url     : https://prove2.me/submissions/47aead0b-d176-44a1-977c-5454faa303f7

import Definitions.hex_57.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WField
import Definitions.hex_a1.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_HermitianFormStandardFrameVanishes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypW PI.LocMassTypW.WGramP
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
theorem solution (v : HeightOneSpectrum (𝓞 F)) (e : E) :
    sigR (Fv F v) σ (inclR (Fv F v) e) = inclR (Fv F v) (σ e) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold sigR; try unfold inclR; first | rfl | ring | abel | norm_num | simp_all | grind)
