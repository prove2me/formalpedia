-- Prove2me | solution 1 for GlobalTheory.T.unitaryGroup_realPoints_equiv_pi_indefiniteUnitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:17:01.100253+00:00
-- url     : https://prove2.me/submissions/b0622318-b3e9-4a2e-b3ff-1611f0800d51

import Mathlib
import Definitions.hex_0c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryGroupRealPointsEquivPiIndefiniteUnitary
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_7c.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryGroupRealPointsEquivPiIndefiniteUnitaryStatement
import Theorems.hex_43.hex_79.Thm_GlobalTheory_Mem_InfGroup_real_points


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.Mem.Vol
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (M : ℕ) (J : Matrix (Fin M) (Fin M) E) (I : Type) [Fintype I] (τ : I → (E →+* ℂ)) (θ : I → (Ainf F ⊗[F] E →+* ℂ)) (P Q : I → ℕ) (A : ∀ i, Matrix (Fin (P i) ⊕ Fin (Q i)) (Fin M) ℂ), IsCMExt F E σ → IsCMFam τ → (∀ i, IsInfEmb (τ i) (θ i)) → (∀ i, Formalism.UG.HasSignature (J.map (τ i)) (P i) (Q i)) → (∀ i, (A i)ᴴ * Formalism.UG.Jpq (P i) (Q i) * A i = J.map (τ i)) → ∃ e : HA (Ainf F) σ J ≃ₜ* (∀ i, UpqT (P i) (Q i)), ∀ h i, UpqT.mat (e h i) * A i = A i * ((HA.mat (Ainf F) σ J h : GL (Fin M) (Ainf F ⊗[F] E)) : Matrix (Fin M) (Fin M) (Ainf F ⊗[F] E)).map (θ i) := by
  first | exact @GlobalTheory.Mem.InfGroup.real_points | exact GlobalTheory.Mem.InfGroup.real_points | (intros; apply GlobalTheory.Mem.InfGroup.real_points <;> assumption)
end _root_.GlobalTheory.T
