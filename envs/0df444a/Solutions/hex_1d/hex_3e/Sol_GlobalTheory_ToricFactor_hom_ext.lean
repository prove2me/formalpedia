-- Prove2me | solution 1 for GlobalTheory.ToricFactor.hom_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:42:20.377727+00:00
-- url     : https://prove2.me/submissions/40532a52-ccc9-4c10-8af3-5629ab162569

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_dc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ToNatAddValMul
import Definitions.hex_40.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PropEOfAdmissible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open scoped TensorProduct
open GlobalTheory GlobalTheory.ToricFactor
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} (X : NTw D.R D.host D.what₂ D.LL0 N)
variable {X}
namespace GlobalTheory.ToricFactor
theorem _root_.solution {i : X.Tw} {Q : Finset (PlE D.host)} {A : Type} [CommGroup A] {ψ ψ' : X.RCG i Q →* A}
    (h : ∀ g, ψ (X.art i Q g) = ψ' (X.art i Q g)) : ψ = ψ' := by
  ext x
  obtain ⟨g, rfl⟩ := X.art_surj i Q x
  exact h g
end GlobalTheory.ToricFactor
