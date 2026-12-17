-- Prove2me | Definitions.hex_27.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanGeTransferDictionary
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanGeTransferDictionary
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:15:10.376615+00:00
-- url     : https://prove2.me/theorems/27095572-bb59-5e48-91a2-a3c4bb2a2a1f
-- title:
--   Mean Ge Transfer Dictionary
-- statement:
--   Definitions and structural lemmas for Mean Ge Transfer Dictionary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeanGeTransferDictionary.lean

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d6.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPnormEq
import Definitions.hex_7b.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValLeOneOfIsIntegral
import Definitions.hex_79.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingFrameDeltaChange
import Definitions.hex_1c.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyKeySecOfFamily
import Definitions.hex_57.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactificationChangePreservesAlgebraicValuesStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor
  ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.FieldBC GlobalTheory.FieldBCModel GlobalTheory.FlatLine GlobalTheory.OneMapAll Filter
open scoped ENNReal Classical
namespace GlobalTheory.SlopeDesc
section Gen
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c c' : Coeff l} (hle : c.F ≤ c'.F) {r : ℕ}
  {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r} {U' : ∀ σ : c'.F →+* ℂ, Unf Xo c' σ r} {xr : ℝ}
def rdExt {σ : c.F →+* ℂ} (σ' : c'.F →+* ℂ) (h : ∀ a, σ' (incF c c' hle a) = σ a) (V : Unf Xo c σ r) (f : Rul Xo c') :
    FDSec V.X := rdU (unfExt hle σ' h V) f
def IsDual {d : ℕ} (N : ℕ) (b bs : Fin d → c'.F) : Prop :=
  ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra c.F Ω], ∃ (n : ℕ) (s : Fin n → (c'.F →+* Ω))
    (_ : ∀ k a, s k (incF c c' hle a) = algebraMap c.F Ω a),
    ∀ i j, ∑ k, s k (bs j) * s k (b i) = if i = j then (N : Ω) else 0
variable (hU : UnifOf U xr) (hU' : UnifOf U' xr) (hκ : Nonempty (GlobalTheory.ShFam.KeySec Xo c)) (hpq : 1 ≤ Dw.p + Dw.q)
  {G : WTZ E} (hG : Decr Dw G) {Z : Comp Xo c} {Z' : Comp Xo c'} (hZ : rulBC hle (idem Z) = idem Z')
  {d N : ℕ} {b bs : Fin d → c'.F} (hN : N ≠ 0) (hd : IsDual hle N b bs)
  (hb : ∀ (e : Ix Dw → ℤ), ∀ f' ∈ AllWt.secZ Xo c' e, ∃ fs : Fin d → Rul Xo c, (∀ j, fs j ∈ AllWt.secZ Xo c e) ∧
    f' = ∑ j, b j • rulBC hle (fs j))
end Gen
end GlobalTheory.SlopeDesc


