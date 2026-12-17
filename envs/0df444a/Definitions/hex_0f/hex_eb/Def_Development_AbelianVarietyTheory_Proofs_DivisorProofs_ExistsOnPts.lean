-- Prove2me | Definitions.hex_0f.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOnPts
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOnPts
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T06:33:12.757802+00:00
-- url     : https://prove2.me/theorems/0feb4a5d-d317-5158-a619-747f28b98f4e
-- title:
--   Exists On Pts
-- statement:
--   Definitions and structural lemmas for Exists On Pts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOnPts.lean

import Mathlib
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_58.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChernOn
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_36.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackSmoothFunctionCInfAt
import Definitions.hex_47.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeMixedLinearRoot
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open scoped ENNReal Classical
open MvPolynomial GlobalTheory.ArInt
open CategoryTheory AlgebraicGeometry GlobalTheory GlobalTheory.Mean4O GlobalTheory.HermLB
set_option autoImplicit false
noncomputable section
open GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ShFam.Pad
namespace GlobalTheory.FlatSecCover
variable {D : D7} (O : Setup D)
def lineAdl (c : O.s.Comp) (B : ℝ) (st : ((D.host.E →+* ℂ) × ℕ) ⊕ ℕ) : Adl (cxSt D.what₂.LL) (O.var c) :=
  O.adl0 c (Finsupp.single (ArIn.ind (FlagAr.setB O.Y B), none, st) 1)
def rootFn (c : O.s.Comp) (B : ℝ) (x : D.what₂.Tau × Fin O.N) (z : (O.var c).X) : (O.var c).Fn :=
  if (x.2 : ℕ) < O.j then genAt (lineAdl O c B (.inl (DV.tauEmb D x.1, x.2))).D z
  else (genAt (lineAdl O c B (.inl (conjEmb (DV.tauEmb D x.1), O.N - 1 - x.2))).D z)⁻¹
def rootLn (c : O.s.Comp) (B : ℝ) (x : D.what₂.Tau × Fin O.N) (σ : D.what₂.LL →+* ℂ) (y : Pts (O.var c) σ) : ℝ :=
  if (x.2 : ℕ) < O.j then lnAdl (lineAdl O c B (.inl (DV.tauEmb D x.1, x.2))) σ y
  else -lnAdl (lineAdl O c B (.inl (conjEmb (DV.tauEmb D x.1), O.N - 1 - x.2))) σ y
def detFn (c : O.s.Comp) (B : ℝ) (τ : D.what₂.Tau) (z : (O.var c).X) : (O.var c).Fn :=
  ∏ i : Fin O.N, rootFn O c B (τ, i) z
def detLn (c : O.s.Comp) (B : ℝ) (τ : D.what₂.Tau) (σ : D.what₂.LL →+* ℂ) (y : Pts (O.var c) σ) : ℝ :=
  ∑ i : Fin O.N, rootLn O c B (τ, i) σ y
end GlobalTheory.FlatSecCover


