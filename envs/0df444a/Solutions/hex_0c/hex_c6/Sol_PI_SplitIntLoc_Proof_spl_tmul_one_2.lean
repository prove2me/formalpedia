-- Prove2me | solution 2 for PI.SplitIntLoc.Proof.spl_tmul_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:24:28.294499+00:00
-- url     : https://prove2.me/submissions/2f39ae25-afa3-47fb-82ec-cc536f13694d

import Mathlib
import Definitions.hex_86.hex_da.Def_Formalism_PeriodIntegrals_SplitIntLoc
import Definitions.hex_9a.hex_3d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SplitPrimeIntegers_EmbMemOfIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped TensorProduct
noncomputable section
open PI PI.SplitIntLoc PI.SplitIntLoc.Proof
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
variable {v} (spl : E ⊗[F] (v.adicCompletion F) ≃+* (v.adicCompletion F) × (v.adicCompletion F))
theorem solution (e : E) :
    spl (e ⊗ₜ[F] 1) = (emb spl (RingHom.fst (v.adicCompletion F) (v.adicCompletion F)) e, emb spl (RingHom.snd (v.adicCompletion F) (v.adicCompletion F)) e) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
