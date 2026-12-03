-- Prove2me | Definitions.hex_d1.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviOntoS
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviOntoS
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T07:50:31.55473+00:00
-- url     : https://prove2.me/theorems/d13d3d92-64e9-5472-8ed5-22d32b5b44cd
-- title:
--   Norm Steps Levi Onto S
-- statement:
--   Definitions and structural lemmas for Norm Steps Levi Onto S, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/NormStepsLeviOntoS.lean

import Mathlib
import Definitions.hex_ae.hex_11.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.PoincareInHH.PoincareSetting Matrix
namespace Formalism.L2.SG.Pf.NormSteps
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace LeviOntoSPf
variable {D : D7}
def fixV (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u : D.what₂.Word) : Set (VA X.B.I) :=
  Set.range (fun a => incl X.B.I (X.eR a)) ∪ Set.range (fun a => incl X.B.I (X.fR a)) ∪
    {X.B.I.fmat (X.xu u)⁻¹ *ᵥ incl X.B.I (X.zR u)}
variable {X : Formalism.L2.SG.HidaSetting.HidaSetting D} (TR : TypedRed X) (u : D.what₂.Word)
def KappaOnto : Prop :=
  ∀ s : Iof TR, ∃ κ : X.B.I.Gf, κ ∈ X.B.I.Kset ∧ (∀ y ∈ fixV X u, X.B.I.fmat κ *ᵥ y = y) ∧ levi TR κ = s
variable (X)
def IsDualFrame (η : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) (b d : Fin D.R.k → VA X.B.I) : Prop :=
  η ∈ IntAf X.B.I.F X.B.I.E ∧ η * η = η ∧ η * X.ew = η ∧ ZMod' X.B.I X.B.g (X.ew - η) ∧
    (∀ s ∈ IntAf X.B.I.F X.B.I.E, ∃ s' ∈ IntAf X.B.I.F X.B.I.E,
      η * ((1 + (X.B.g : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) * s) * s') = η) ∧
    (∀ i, b i ∈ X.B.I.Lf ∧ d i ∈ X.B.I.Lf ∧ η • b i = b i ∧ sigA X.B.I η • d i = d i) ∧
    (∀ y ∈ fixV X u, ∀ i, hA X.B.I y (b i) = 0 ∧ hA X.B.I y (d i) = 0) ∧
    (∀ i j, hA X.B.I (d i) (b j) = if i = j then η else 0) ∧
    ∀ i j, ZMod' X.B.I X.B.g (hA X.B.I (X.bwd i) (b j) - if i = j then X.ew else 0) ∧
      ZMod' X.B.I X.B.g (hA X.B.I (d i) (X.bw j) - if i = j then X.ew else 0)
def DualFrame : Prop := ∃ η b d, IsDualFrame X u η b d
def SIdem : Prop :=
  ∃ ε ∈ IntAf X.B.I.F X.B.I.E, ε * ε = ε ∧ sigA X.B.I ε = ε ∧ ZMod' X.B.I X.B.g (1 - ε) ∧
    ∀ s ∈ IntAf X.B.I.F X.B.I.E, ∃ s' ∈ IntAf X.B.I.F X.B.I.E,
      ε * ((1 + (X.B.g : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) * s) * s') = ε
def FrameOfS : Prop := SIdem X → DualFrame X u
variable {X}
def LeviElt : Prop :=
  ∀ η b d, IsDualFrame X u η b d → ∀ C C' : Matrix (Fin D.R.k) (Fin D.R.k) (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F),
    (∀ i j, C i j ∈ IntAf X.B.I.F X.B.I.E ∧ C' i j ∈ IntAf X.B.I.F X.B.I.E) →
    η • (C * C') = η • (1 : Matrix (Fin D.R.k) (Fin D.R.k) _) →
    η • (C' * C) = η • (1 : Matrix (Fin D.R.k) (Fin D.R.k) _) →
    ∃ κ : X.B.I.Gf, κ ∈ X.B.I.Kset ∧ (∀ y ∈ fixV X u, X.B.I.fmat κ *ᵥ y = y) ∧
      ∀ v, leviM TR κ v = C.map (resT TR v)
def MatLift : Prop :=
  ∀ η : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F, η ∈ IntAf X.B.I.F X.B.I.E → η * η = η → η * X.ew = η →
    ZMod' X.B.I X.B.g (X.ew - η) →
    (∀ s ∈ IntAf X.B.I.F X.B.I.E, ∃ s' ∈ IntAf X.B.I.F X.B.I.E,
      η * ((1 + (X.B.g : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) * s) * s') = η) →
    ∀ s : Iof TR, ∃ C C' : Matrix (Fin D.R.k) (Fin D.R.k) (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F),
      (∀ i j, C i j ∈ IntAf X.B.I.F X.B.I.E ∧ C' i j ∈ IntAf X.B.I.F X.B.I.E) ∧
      η • (C * C') = η • (1 : Matrix (Fin D.R.k) (Fin D.R.k) _) ∧
      η • (C' * C) = η • (1 : Matrix (Fin D.R.k) (Fin D.R.k) _) ∧
      ∀ v, C.map (resT TR v) = ((s v : GL (Fin D.R.k) (TR.Fq v)) : Matrix (Fin D.R.k) (Fin D.R.k) (TR.Fq v))
variable {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)} (cs : ColSys X u what₂)
end LeviOntoSPf
end Formalism.L2.SG.Pf.NormSteps


