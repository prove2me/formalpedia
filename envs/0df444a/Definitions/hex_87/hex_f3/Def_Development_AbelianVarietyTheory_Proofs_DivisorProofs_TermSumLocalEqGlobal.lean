-- Prove2me | Definitions.hex_87.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TermSumLocalEqGlobal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TermSumLocalEqGlobal
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T13:29:31.788766+00:00
-- url     : https://prove2.me/theorems/87f3f3e0-a476-530e-98f1-f6611bf43c58
-- title:
--   Term Sum Local Eq Global
-- statement:
--   Definitions and structural lemmas for Term Sum Local Eq Global, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TermSumLocalEqGlobal.lean

import Mathlib
import Definitions.hex_0f.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHtFunGenericIff
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_dd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMonomialEqProd
import Definitions.hex_65.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArTopTrue
import Definitions.hex_8d.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagAtWholeSymbolReindexedStatement
import Definitions.hex_ac.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairStatementOfHeightAlterationStatement
import Definitions.hex_17.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainStatementOfPublishedInputsStatement
import Definitions.hex_93.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOfHasChainAtPrime
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootLetterInjective
import Definitions.hex_bc.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleModelCommutes
import Definitions.hex_ba.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenAwayAgree
import Definitions.hex_1e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LetterHeightDifferenceBounded
import Definitions.hex_1e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialNumeratorLinearExtension
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_de.hex_85.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UniformizationBase_IsUnifBase_out
import Theorems.hex_94.hex_29.Thm_GlobalTheory_RingChain_FrobLin_ind
import Theorems.hex_70.hex_0c.Thm_GlobalTheory_ShFam_HolFrames_letterOf_inl
import Theorems.hex_74.hex_6b.Thm_GlobalTheory_ShFam_Pad_AdmTest_letterOf_inl
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_SymLin_Rep_out
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx
open scoped Classical
open MvPolynomial
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HodgeLat
section Cover
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
end Cover
section Syms
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l}
  {Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c (algebraMap (𝓞 c.F) c.F)} {F : Type} [Field F] [NumberField F] {e : F ≃+* c.F}
  (Y : FlagCpt Z e)
end Syms
section Comp
open Formalism.DegreeFormula Formalism.BasicNotions.DV GlobalTheory.VdmRec GlobalTheory.Published
def Good {E : Type} [Field E] (R : ℝ) (w : Sym E →₀ ℤ) : Prop :=
  ∀ a ∈ w.support, {q | a.1 q = true}.Finite ∧ a.2.1 = some R
variable {D : D7} {O : Setup D}
end Comp
section Alg
end Alg
section Pair
open Formalism.DegreeFormula Formalism.BasicNotions.DV GlobalTheory.VdmRec GlobalTheory.Published GlobalTheory.PairTerm GlobalTheory.ShFam.Pad.LieGen GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison Formalism.L2.Geo
variable {D : D7} (O : Setup D)
end Pair
section Lines
open Formalism.DegreeFormula Formalism.BasicNotions.DV GlobalTheory.VdmRec GlobalTheory.Published GlobalTheory.PairTerm GlobalTheory.ShFam.Pad.LieGen GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison Formalism.L2.Geo
variable {D : D7} (O : Setup D)
abbrev Vr : Type := Rt D.what₂.Tau O.N ⊕ (Fin (D.R.f * O.N) ⊕ Fin (D.R.f * O.N))
def ln : Vr O → Ln O.S.Dw
  | .inl r => (decide ¬ (r.2 : ℕ) < O.j, ⟨.inl ((rootLetter O.S r).1, (rootLetter O.S r).2), by
      rw [AdmTest.letterOf_inl]; rfl⟩)
  | .inr (.inl k) => (false, ⟨.inr k, by rw [letterOf_whole]; rfl⟩)
  | .inr (.inr k) => (true, ⟨.inr k.rev, by rw [letterOf_whole]; rfl⟩)
def fa (a : ℕ → Bool) (R : ℝ) (v : Vr O) : Sym D.host.E →₀ ℤ := lnSym a (some R) (ln O v)
def dl (K : Type) [CommRing K] : MvPolynomial (Vr O) K :=
  ∑ r : Rt D.what₂.Tau O.N, (if (r.2 : ℕ) < O.j then -X (.inl r) else X (.inl r)) - ∑ k, X (.inr (.inr k))
section Model
variable {p : ℕ} [Fact p.Prime] {W : ValuationSubring ℂ} {hW : (p : ℂ) ∈ W.nonunits}
  (z : AdmAt O.S O.κ (Fact.out : p.Prime) hW) (jc : KW p →+* ℂ)
def lb (x : Bool × Vr O) : (mdlOf z jc).Z.LB := lnLB z x.1 (ln O x.2)
def dv (l : Fin (D.R.f * O.N) ⊕ Fin (D.R.f * O.N)) : (mdlOf z jc).Z.VDiv :=
  vdiv Fact.out hW (dimFl D.what₂.Tau O.N) _ _ (lnId z Fact.out hW (ln O (.inr l)))
end Model
end Lines
section Main
open Formalism.DegreeFormula Formalism.BasicNotions.DV GlobalTheory.VdmRec GlobalTheory.Published GlobalTheory.PairTerm GlobalTheory.ShFam.Pad.LieGen GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison Formalism.L2.Geo
open GlobalTheory.FlagPoly GlobalTheory.CovTestDR
variable {D : D7} (O : Setup D)
def pw : MvPolynomial (Vr O) ℝ := ∑ l, X (.inr l) ^ 2
def fb (S : Finset ℕ) (p : ℕ) (R : ℝ) (x : Bool × Vr O) : Sym D.host.E →₀ ℤ :=
  fa O (Function.update (ArIn.ind S) p x.1) R x.2
variable {O}
end Main
end GlobalTheory.HodgeLat
end


