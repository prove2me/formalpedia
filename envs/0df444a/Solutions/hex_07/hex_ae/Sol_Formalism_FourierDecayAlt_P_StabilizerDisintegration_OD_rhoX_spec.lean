-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.OD.rhoX_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:31:21.630617+00:00
-- url     : https://prove2.me/submissions/0fea1147-72ac-463f-a9e6-f05b93561e1a

import Definitions.hex_7f.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCharacterOneOfProduct
import Definitions.hex_4c.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightStabilizerMem
import Theorems.hex_c6.hex_59.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_exists_rho
import Theorems.hex_a6.hex_8f.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_UC_lowS_eq_low


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.OD
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable (S : B.RealPlaceData k r Wp Wq) {γ : B.Mat k r} (hγ : γ ∈ B.GV k r) {w : Equiv.Perm (Fin (r + 1))}
  {d : Fin (r + 1) → ℂ} (hd : ∀ a, d a ≠ 0) (hZw : Zhat k r S.z S.z' γ = C2.monoP w d)
  (hpos : 0 < Gf k r S.z S.z' γ)
  (e : ((C2.Lstidx w → ℂ) × (C2.LPidx w → ℂ)) ≃ᵐ (G.UT (r + 1) → ℂ))
  (he : ∀ p, G.upper (e p) = (lowS w p.1)ᴴ * (lowP w p.2)ᴴ)
include hγ hd hZw hpos
namespace Formalism.FourierDecayAlt.P.StabilizerDisintegration.OD
theorem _root_.solution (x : C2.Lstidx w → ℂ) :
    rhoX S γ w x ∈ C6.Rset γ ∧ C2.uMap k r S.z (rhoX S γ w x) = (lowS w x)ᴴ := by
  have h := Dx2.Rad.exists_rho S hγ hpos hd hZw x
  have e1 : rhoX S γ w x = h.choose := by
    show Formalism.FourierDecayAlt.D.rhoOfU S γ (Dx2.Rad.low w x)ᴴ = _
    unfold Formalism.FourierDecayAlt.D.rhoOfU
    rw [dif_pos h]
  rw [e1, UC.lowS_eq_low]
  exact h.choose_spec
end Formalism.FourierDecayAlt.P.StabilizerDisintegration.OD
