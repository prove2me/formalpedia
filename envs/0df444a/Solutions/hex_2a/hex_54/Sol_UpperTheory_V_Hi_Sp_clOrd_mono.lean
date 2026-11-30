-- Prove2me | solution 1 for UpperTheory.V.Hi.Sp.clOrd_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:36:25.874776+00:00
-- url     : https://prove2.me/submissions/cbc0778b-3a33-4027-b7a1-514ab7c20b15

import Definitions.hex_1d.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_ContinuousTorusCharacter
import Definitions.hex_f8.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_UOpMul
import Definitions.hex_54.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_IwahoriProUnipotentFiniteIndex
import Definitions.hex_d7.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_IwMemMul
import Definitions.hex_a0.hex_7b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_CtrlEq
import Definitions.hex_8a.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_HeckeFixedLevelSpaces_SpIntMulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Hi
open UpperTheory UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.Sp
variable {Γ Ga Gp : Type} [Group Γ] [Group Ga] [Group Gp] (X : Frame Γ Ga Gp) {O Ω : Type}
    [CommRing O] [IsLocalRing O] [Field Ω] [Algebra O Ω] (W : WtRep X.I O Ω) {m : ℕ}
    (τ : X.Ub →* GL (Fin m) Ω)
namespace UpperTheory.V.Hi.Sp
theorem _root_.solution (φ : X.I.T →* Ωˣ) {c c' : ℕ} (hc : c ≤ c') {U U' : Subgroup X.Ub} (hU : U' ≤ U) :
    X.ClOrd W τ U c φ ≤ X.ClOrd W τ U' c' φ :=
  iSup_mono fun _ _ hF => ⟨⟨⟨hF.1.1.1, fun u hu => hF.1.1.2 u (hU hu)⟩, hF.1.2.1,
    fun y hy => hF.1.2.2.1 y (X.I.Nm_anti hc hy), hF.1.2.2.2⟩, hF.2⟩
end UpperTheory.V.Hi.Sp
