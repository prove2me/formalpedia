-- Prove2me | Definitions.hex_77.hex_af.Def_Development_AutomorphicArithmetic_LocalEmbeddings_PairMain
-- name    : Development_AutomorphicArithmetic_LocalEmbeddings_PairMain
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T07:06:50.77917+00:00
-- url     : https://prove2.me/theorems/77afb529-7c5d-58ec-a8f7-0f5754144d57
-- title:
--   Pair Main
-- statement:
--   Definitions and structural lemmas for Pair Main, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/PairMain.lean

import Mathlib
import Definitions.hex_12.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VdivLnIdFalse
import Definitions.hex_87.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimComponent
import Definitions.hex_5b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteSetResidueLogBound
import Definitions.hex_1f.hex_bb.Def_Development_AutomorphicArithmetic_LocalEmbeddings_VertCmp
import Definitions.hex_26.hex_9e.Def_Development_AutomorphicArithmetic_DivisorFrames_PdegEqOfIsDeg
import Definitions.hex_c6.hex_6f.Def_Development_AutomorphicArithmetic_DivisorFrames_GenericIsoSectionsLog
import Definitions.hex_98.hex_c5.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsMetricGenericOpen
import Definitions.hex_01.hex_28.Def_Development_AutomorphicArithmetic_DivisorFrames_ArithmeticFunctionInducedBound
import Definitions.hex_d0.hex_bf.Def_Development_AutomorphicArithmetic_DivisorFrames_AdmissiblePointDiscreteValuation
import Definitions.hex_15.hex_d8.Def_Development_AutomorphicArithmetic_DivisorFrames_AdmissiblePointCharts
import Definitions.hex_d9.hex_f9.Def_Development_AutomorphicArithmetic_DivisorFrames_NormalModelComplexCompatAlt
import Definitions.hex_21.hex_b5.Def_Development_AutomorphicArithmetic_DivisorFrames_AdmissiblePointLatticeNorm
import Definitions.hex_17.hex_8d.Def_Development_AutomorphicArithmetic_DivisorFrames_AdmissiblePointHeightCompat
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.Toroidal
open GlobalTheory.VertCmp GlobalTheory.Mean4O
open scoped Classical
namespace GlobalTheory.PairMain
open GlobalTheory.PairTerm
section Read
end Read
section Syms
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
variable {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l}
  {F : Type} [Field F] [NumberField F] {e : F ≃+* c.F}
end Syms
section Up
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {p : ℕ} {hp : p.Prime} {W : ValuationSubring ℂ}
  {hW : (p : ℂ) ∈ W.nonunits} (z : AdmAt S κ hp hW)
end Up
section Sums
end Sums
section Place
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ} (fl : s.Flag)
  (hd : ∀ k, (fl.C k).Y.dim = Formalism.DegreeFormula.dimFl D.what₂.Tau N) {p : ℕ} (hp : p.Prime) {W : ValuationSubring ℂ}
  (hW : (p : ℂ) ∈ W.nonunits) (z : AdmAt S κ hp hW) [IsDiscreteValuationRing (z.Z.i.c.V W)]
  (ε : D.what₂.LL →+* z.Z.i.c.F) (b : 𝓞 D.what₂.LL →+* z.Z.i.c.V W)
  (hε : ∀ x, ((ε x : z.Z.i.c.F) : ℂ) = D.what₂.embLL x)
  (hb : ∀ x : 𝓞 D.what₂.LL, ((b x : z.Z.i.c.V W) : z.Z.i.c.F) = ε (x : D.what₂.LL))
end Place
section Place
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ} (fl : s.Flag)
  (hd : ∀ k, (fl.C k).Y.dim = Formalism.DegreeFormula.dimFl D.what₂.Tau N) {p : ℕ} (hp : p.Prime) {W : ValuationSubring ℂ}
  (hW : (p : ℂ) ∈ W.nonunits) (z : AdmAt S κ hp hW) [IsDiscreteValuationRing (z.Z.i.c.V W)]
  (ε : D.what₂.LL →+* z.Z.i.c.F) (b : 𝓞 D.what₂.LL →+* z.Z.i.c.V W)
  (hε : ∀ x, ((ε x : z.Z.i.c.F) : ℂ) = D.what₂.embLL x)
end Place
section Main
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ} (fl : s.Flag)
  (hd : ∀ k, (fl.C k).Y.dim = Formalism.DegreeFormula.dimFl D.what₂.Tau N) {p : ℕ} [Fact p.Prime]
  {W : Formalism.L2.Geo.PlL D p → ValuationSubring ℂ} (hW : ∀ la, (p : ℂ) ∈ (W la).nonunits)
  (z : ∀ la, AdmAt S κ (Fact.out : p.Prime) (hW la)) [∀ la, IsDiscreteValuationRing ((z la).Z.i.c.V (W la))]
  [∀ la, CharP (ResidueField ((z la).Z.i.c.V (W la))) p]
  (ε : ∀ la, D.what₂.LL →+* (z la).Z.i.c.F) (b : ∀ la, 𝓞 D.what₂.LL →+* (z la).Z.i.c.V (W la))
  (hε : ∀ la x, ((ε la x : (z la).Z.i.c.F) : ℂ) = D.what₂.embLL x)
  (hup : ∀ la, IsUp la.1 (ε la) ((z la).Z.i.c.V (W la)) (b la))
end Main
section OnePlace
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ} {p : ℕ} [Fact p.Prime]
  {W : ValuationSubring ℂ} {hW : (p : ℂ) ∈ W.nonunits}
end OnePlace
end GlobalTheory.PairMain
end


