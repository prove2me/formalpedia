-- Prove2me | Definitions.hex_e0.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamModelOfHypotheses
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamModelOfHypotheses
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T06:49:34.165308+00:00
-- url     : https://prove2.me/theorems/e0524730-4d11-51ed-aa36-cb4553aaadcc
-- title:
--   Ram Model Of Hypotheses
-- statement:
--   Definitions and structural lemmas for Ram Model Of Hypotheses, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RamModelOfHypotheses.lean

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_0e.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayAgree
import Definitions.hex_38.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NatCastNeZeroG
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_d7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicDivisorInducedNeg
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootLetterInjective
import Definitions.hex_55.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedMetricArithmeticFunctionShiftStatement
import Definitions.hex_2e.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeFlagWholeSymbolMultiple
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_ArcPull_IsFibreIso_fam
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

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
open NumberField MvPolynomial CategoryTheory AlgebraicGeometry IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ConstLat GlobalTheory.ArInt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Published
open GlobalTheory.ShFam.Pad.LieGen
open scoped Classical
namespace GlobalTheory.EigWhole.Assemble
section General
def sgnSub (ι : Type) : MvPolynomial (ι ⊕ ι) ℝ →ₐ[ℝ] MvPolynomial ι ℝ := aeval (Sum.elim X fun i => -X i)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β} {F : Type} [Field F] [NumberField F] {e : F ≃+* c.F} (Y : FlagCpt Z e)
end General
variable {D : D7} (O : Setup D)
def rootAt : Fin (D.R.f * O.N) ⊕ Fin (D.R.f * O.N) → DV.Rt D.what₂.Tau O.N :=
  Sum.elim (rootEquiv O.S) fun k => rootEquiv O.S k.rev
def eigVar (i : Fin (D.R.f * O.N) ⊕ Fin (D.R.f * O.N)) : Var O ⊕ Var O :=
  if (((rootAt O i).2 : ℕ) < O.j ↔ i.isLeft) then .inl (.inl (rootAt O i)) else .inr (.inl (rootAt O i))
def famD (T : Finset ℕ) (R : ℝ) : Var O ⊕ Var O → Sym D.host.E →₀ ℤ := Sum.elim (fam O T R) fun i => -fam O T R i
def wholeVar (i : Fin (D.R.f * O.N) ⊕ Fin (D.R.f * O.N)) : Var O ⊕ Var O := .inl (.inr i)
def adlD (T : Finset ℕ) (R : ℝ) (c : O.s.Comp) (i : Var O ⊕ Var O) :
    GlobalTheory.TrueGeo.Adl (GlobalTheory.TrueGeo.cxSt D.what₂.LL) (O.var c) := adlOf (O.Φ.C c) (O.met.hm c) (famD O T R i)
end GlobalTheory.EigWhole.Assemble
namespace GlobalTheory.EigWhole
open Assemble
end GlobalTheory.EigWhole
end


