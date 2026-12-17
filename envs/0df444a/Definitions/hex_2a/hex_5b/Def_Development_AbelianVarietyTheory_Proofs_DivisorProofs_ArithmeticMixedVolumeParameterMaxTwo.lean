-- Prove2me | Definitions.hex_2a.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticMixedVolumeParameterMaxTwo
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticMixedVolumeParameterMaxTwo
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T06:15:12.239482+00:00
-- url     : https://prove2.me/theorems/2a5ba474-771c-5f8d-a609-33b45ca0fc7e
-- title:
--   Arithmetic Mixed Volume Parameter Max Two
-- statement:
--   Definitions and structural lemmas for Arithmetic Mixed Volume Parameter Max Two, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticMixedVolumeParameterMaxTwo.lean

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open MvPolynomial Formalism.BasicNotions.DV
open MvPolynomial Formalism.BasicNotions.DV
namespace GlobalTheory.ShFam.ParamTwo
open GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo
def lift2 {E : Type} [Field E] (a : Sym E) : Sym E := (a.1, a.2.1.map (max · 2), a.2.2)
def HasPar {E : Type} [Field E] (R : ℝ) (w : Sym E →₀ ℤ) : Prop := ∀ b ∈ w.support, b.2.1 = some R
section Free
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
variable {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
  {F : Type} [Field F] [NumberField F] {e : F ≃+* c.F} (Y : FlagCpt Z e)
end Free
end GlobalTheory.ShFam.ParamTwo
namespace GlobalTheory.ShFam.ParamTwo
open GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo
section FinalTheorems
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} (s : FinalTheorems S κ)
noncomputable def mixE (Sx : Finset ℕ) (R : ℝ) (p : ℕ) : MvPolynomial (Vm D.what₂.Tau N) ℝ →ₐ[ℝ] MvPolynomial (Sym D.host.E →₀ ℤ) ℝ :=
  MvPolynomial.aeval fun v => match v with
    | Sum.inl (b, x) => MvPolynomial.X (rootSym S.Dw (Function.update (ArIn.ind Sx) p b) (some R) (tauEmb D x.1) x.2)
    | Sum.inr (b, k) => MvPolynomial.C ((k.factorial : ℝ)⁻¹) *
        ∑ l : Fin (D.R.f * N) ⊕ Fin (D.R.f * N), MvPolynomial.X (wholeSym (Function.update (ArIn.ind Sx) p b) (some R) l) ^ k
variable (fl : s.Flag) {C : CxSt D.what₂.LL} (hm : ∀ k, Mets (fl.C k) C)
end FinalTheorems
end GlobalTheory.ShFam.ParamTwo


