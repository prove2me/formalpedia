-- Prove2me | Definitions.hex_0f.hex_76.Def_Formalism_SharpRestriction_InertJacobiLevels_TieTTwValsOfMem
-- name    : Formalism_SharpRestriction_InertJacobiLevels_TieTTwValsOfMem
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T05:37:14.30805+00:00
-- url     : https://prove2.me/theorems/0f76109d-24e5-561d-b3c3-29f698e14291
-- title:
--   Tie TTw Vals Of Mem
-- statement:
--   Definitions and structural lemmas for Tie TTw Vals Of Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TieTTwValsOfMem.lean

import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
section Drop
variable {D : D7} (L0 : SizeData₂ D) (X0 : G.Inst D L0) (K : G.Consts) (Cr : ℝ)
  (len : D.what₂.Word → D.what₂.places.Pl → ℚ) (hw : 1 ≤ L0.sc.w'' D.R.n)
  (hg : ∀ i, ¬ (G.IsResidueClassZero D (D.host.g i) ∨ G.IsSg D (D.host.g i)))
  (hu : ∀ w, D.what₂.muAt w = D.what₂.mu0 → ∀ j, 1 ≤ j → j ≤ D.R.m → Fval L0 j w = 0)
def tieL : SizeData₂ D := tieWeightData L0 X0 K {p | NoGain X0 K Cr p} len hw hg hu
def tieX : G.Inst D (tieL L0 X0 K Cr len hw hg hu) := tieInst L0 X0 K {p | NoGain X0 K Cr p} len hw hg hu
end Drop
structure FieldData where
  φ : Formalism.HC.Frame
  E : Type
  [fld : Field E]
  [nf : NumberField E]
  gal : (E ≃ₐ[ℚ] E) ≃* φ.GG
  N : ℕ
  ζ : CyclotomicField N ℚ
  a : E
  b : E
attribute [instance] FieldData.fld FieldData.nf
def FieldData.e (F : FieldData) : ℕ := F.φ.e
abbrev FieldData.Lf (F : FieldData) : Type := F.E
def FieldData.hval (F : FieldData) (p : ℕ) : ℕ :=
  (F.φ.iotaInv (Classical.epsilon (fun g : F.φ.GG =>
    ∃ (P : Ideal (𝓞 F.E)) (_ : P.IsPrime) (_ : P.LiesOver (Ideal.span {(p : ℤ)}))
      (σ : F.E ≃ₐ[ℚ] F.E), IsArithFrobAt ℤ σ P ∧ F.gal σ = g)).2).val
def fieldDataH (x : Σ R : Ranks, Host R) : FieldData :=
  ⟨x.1.toFrame, x.2.E, x.2.gal, x.2.condN, x.2.cycZeta, x.2.sqq, x.2.sqd⟩
def fieldData (D : D7) : FieldData := fieldDataH ⟨D.R, D.host⟩
section Totals
variable {D : D7} (L0 : SizeData₂ D) (X0 : G.Inst D L0) (K : G.Consts) (dr : Set ℕ)
  (len : D.what₂.Word → D.what₂.places.Pl → ℚ) (hw : 1 ≤ L0.sc.w'' D.R.n)
  (hg : ∀ i, ¬ (G.IsResidueClassZero D (D.host.g i) ∨ G.IsSg D (D.host.g i)))
  (hu : ∀ w, D.what₂.muAt w = D.what₂.mu0 → ∀ j, 1 ≤ j → j ≤ D.R.m → Fval L0 j w = 0)
def UnderSupp (p : ℕ) : Prop :=
  (p : ℝ) ≤ L0.sc.X'' D.R.n ∨ p ∈ ({D.host.d, D.host.g 0, D.host.g 1} : Finset ℕ) ∨
    ∃ w ∈ L0.supp, D.what₂.places.resChar w = p
end Totals
end Formalism.MainNotions.Inhab
end


