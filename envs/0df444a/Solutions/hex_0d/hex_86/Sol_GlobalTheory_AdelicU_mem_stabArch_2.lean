-- Prove2me | solution 2 for GlobalTheory.AdelicU.mem_stabArch
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:10:41.023806+00:00
-- url     : https://prove2.me/submissions/cd3841c8-7a34-4c5b-ad74-f87712f8847a

import Mathlib
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
omit [NumberField E]
variable {σ J} {L : Submodule (𝓞 E) (Fin n → E)} {S : Finset (HeightOneSpectrum (𝓞 F))}
theorem solution {w : InfinitePlace F} {b : GL (Fin n) (w.Completion ⊗[F] E)} {g : GArch σ J w} :
    g ∈ stabArch σ J w b ↔ b⁻¹ * matHom _ σ J g * b ∈ UJ (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR _ σ) 1 := by 
  exact Iff.rfl
