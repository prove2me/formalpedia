-- Prove2me | Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
-- name    : Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T11:30:31.47139+00:00
-- url     : https://prove2.me/theorems/66a43381-09c1-5c80-ab9e-8de11bd154d2
-- title:
--   Fr Link
-- statement:
--   Definitions and structural lemmas for Fr Link, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/FrLink.lean

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_f6.hex_8f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ColDict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.UG NumberField IsDedekindDomain Matrix Formalism.L2.SG.HidaSetting Formalism.L2.SG.ColDict
open scoped TensorProduct
namespace GlobalTheory.St.G
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def Mq (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V) : Submodule (𝓞 D.host.E) (Fin (D.R.N 0) → D.host.E) :=
  (VS D).L0.comap ((Fintype.linearCombination D.host.E (qFr wt)).restrictScalars (𝓞 D.host.E))
def embA (X : HidaSetting D) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] Ad D.host.F)
    (x : Fin (D.R.N 0) → D.host.E ⊗[D.host.F] Ad D.host.F) : VA X.B.I :=
  ∑ j, ιA.symm (x j) • qA X wt j
abbrev FrQ (D : D7) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V) : Type :=
  AdFrame (Formalism.L2.Forms.sigD D) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (hat D.host.F (Mq wt))
    (D.host.g 0 * D.host.g 1) D.R.k
def FrLink (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] Ad D.host.F) (Fr : FrQ D wt) : Prop :=
  Fr.eps = ιA X.ew ∧
  (∀ i, embA X wt ιA (Fr.b i) - X.B.I.fmat (X.xu u) *ᵥ X.bw i ∈ mL X.B.I X.B.g) ∧
  (∀ i, embA X wt ιA (Fr.bd i) - X.B.I.fmat (X.xu u) *ᵥ X.bwd i ∈ mL X.B.I X.B.g) ∧
  ∀ a, Fr.psi a = X.psiEf (ιA.symm a)
end GlobalTheory.St.G
end


