-- Prove2me | solution 1 for GlobalTheory.SlopeRec.facWith_mmax
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:56:20.018892+00:00
-- url     : https://prove2.me/submissions/62b79913-36b1-4960-a293-5f84298dee09

import Mathlib
import Definitions.hex_36.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaExponentIdentities
import Definitions.hex_e3.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonnegOfMemCStarSet
import Definitions.hex_8e.hex_2a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HalfLatticeTypes
import Definitions.hex_99.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_MemRangeOfIsAlgebraicRatFun
import Definitions.hex_da.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FacWithCsNonneg
import Theorems.hex_0a.hex_cc.Thm_GlobalTheory_AllWt_slopeMax_slopeMin_eq
import Theorems.hex_cf.hex_d3.Thm_GlobalTheory_SlopeRec_latCo_bijective
import Theorems.hex_c7.hex_21.Thm_GlobalTheory_SlopeRec_latCo_eq_bot_iff
import Theorems.hex_8a.hex_83.Thm_GlobalTheory_SlopeRec_latCo_le_iff
import Theorems.hex_12.hex_b6.Thm_GlobalTheory_SlopeRec_zl_latCo
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SlopeRec
open NumberField IsDedekindDomain Module GlobalTheory.AllWt GlobalTheory.CompHt Formalism.HN Formalism.HermitianLatticesTheory
open scoped ENNReal
section Coord
variable {K V W : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable (N : (K →+* ℂ) → V → ℝ) (N' : (K →+* ℂ) → W → ℝ)
variable {N N'}
omit [NumberField K]
end Coord
end GlobalTheory.SlopeRec
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SlopeRec
open NumberField IsDedekindDomain Module GlobalTheory.AllWt GlobalTheory.CompHt Formalism.HN Formalism.HermitianLatticesTheory
open scoped ENNReal
section Coord
variable {K V W : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable (N : (K →+* ℂ) → V → ℝ) (N' : (K →+* ℂ) → W → ℝ)
variable {N N'}
variable [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
variable [StarRing K]
theorem muMaxDef_latCo (h : HasGram N) {L : Submodule (𝓞 K) V} (hL : L.FG) (h0 : L ≠ ⊥) :
    muMaxDef (Pi.basisFun K (Fin (cDim N))) (frameCo N) (latCo N L) = slopeMax_sq N L := by
  obtain ⟨b, hb, h1, -⟩ := exists_basis_co h
  rw [(slopeMax_slopeMin_eq hb hL h0).1, muMaxDef, muMaxDef, muMax, muMax]
  congr 4
  ext t
  constructor
  · rintro ⟨M, hM, hM0, rfl⟩
    obtain ⟨M, rfl⟩ := (latCo_bijective h).2 M
    exact ⟨M, (latCo_le_iff h).1 hM, mt (latCo_eq_bot_iff h).2 hM0, by rw [Formalism.HN.slope, Formalism.HN.slope, zl_latCo h1]⟩
  · rintro ⟨M, hM, hM0, rfl⟩
    exact ⟨latCo N M, (latCo_le_iff h).2 hM, mt (latCo_eq_bot_iff h).1 hM0,
      by rw [Formalism.HN.slope, Formalism.HN.slope, zl_latCo h1]⟩
end Coord
end GlobalTheory.SlopeRec
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SlopeRec
open NumberField Finset Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Indef.Tree GlobalTheory.IndefiniteRowSideFullHecke.DescentConstants Formalism.HN
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt
open Formalism.L2.Pj hiding kap
open GlobalTheory.CompHt hiding rhoB
variable {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} (Q : ParamsT D L P) {T : Par D} {j : ℕ} {l : Level T.H}
  {Xo : Moduli (T.Dw j) l} {c : Coeff l} (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ D.R.r)
  (dict : ∀ σ, GA D (D.sp.W j) → Σ k, Frame ((U σ).X k).Ψ D.R.r)
variable [StarRing c.F] (h : T.Pins) (hj : InR D j) (CI C2 : ℝ) (Vs : ValFam Xo c) (Hb : Type) [Fintype Hb]
  (NN : Submodule (𝓞 c.F) (cuspW Xo c U (gKap T j)))
  (Ph : cuspW Xo c U (gKapMinus T j) →ₗ[c.F] (Hb → cuspW Xo c U (gKap T j)))
  (e : cuspW Xo c U (gKap T j) →ₗ[c.F] cuspW Xo c U (gKap T j)) (g : ℕ)
local notation "𝐅" => facWith Q U dict h hj CI C2 Vs Hb NN Ph e g
variable {U dict}
theorem solution (hG : GoodAt U dict (gKap T j)) (h0 : latW U (gKap T j) ≠ ⊥) :
    (𝐅).mmax = slopeMax_sq (nrmAt U dict (gKap T j)) (latW U (gKap T j)) := by
  exact muMaxDef_latCo hG.1 hG.2.1 h0
