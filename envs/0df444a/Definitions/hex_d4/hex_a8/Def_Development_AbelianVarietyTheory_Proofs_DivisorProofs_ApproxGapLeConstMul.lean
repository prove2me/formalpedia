-- Prove2me | Definitions.hex_d4.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApproxGapLeConstMul
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApproxGapLeConstMul
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-17T22:50:43.430722+00:00
-- url     : https://prove2.me/theorems/d4a808bd-6c4e-53c2-bcc4-8f0e6f29b529
-- title:
--   Approx Gap Le Const Mul
-- statement:
--   Definitions and structural lemmas for Approx Gap Le Const Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApproxGapLeConstMul.lean

import Mathlib
import Definitions.hex_59.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApxGap
import Definitions.hex_26.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfSqNormEqExpGap
import Definitions.hex_e9.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormPotentialSumSmooth
import Definitions.hex_ab.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorRelationIntegralScaling
import Definitions.hex_37.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPotentialOfMetricExists
import Definitions.hex_62.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjInvGradedReferenceLines
import Definitions.hex_ce.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreSizeAndRangeBoundStatement
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpAndLogPowerLeLinear
import Definitions.hex_41.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulLogInvSqDivLeSmall
import Theorems.hex_30.hex_34.Thm_GlobalTheory_ZH_AbelianPart_ab
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
namespace GlobalTheory.CovHt.Link.GapEst
open AlgebraicGeometry ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.CxPts GlobalTheory.Toroidal
section Gen
variable {F : Type} [Field F] [NumberField F] {Y : Var F} {σ : F →+* ℂ}
noncomputable abbrev lv (y : Pts Y σ) (f : Y.Fn) : ℝ := Real.log ‖ratVal f y‖
end Gen
section Flag
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ}
noncomputable def bdL {x : ToroidalCompactificationData s} {Φ : s.Flag} (P : Mean4O.PolOf x Φ) (k : s.Comp) (d : ℕ) (ka : ℤ)
    (kx : DV.Rt D.what₂.Tau N → ℤ) (σ : D.what₂.LL →+* ℂ) (y : Pts (Φ.C k).Y σ) : ℝ :=
  lv y (genAt (P.ab k).D (under y) ^ ka * ∏ z, genAt (divOf (Φ.C k) (rootExp S z)) (under y) ^ kx z) / d -
    ∑ z : DV.Rt D.what₂.Tau N, P.dir z.1 z.2 *
      lnN (refMet x Φ k σ (rootExp S z)) (genAt (divOf (Φ.C k) (rootExp S z)) (under y)) y -
    lnAdl (P.ab k) σ y / (((P.ab k).n : ℕ) : ℝ)
end Flag
end GlobalTheory.CovHt.Link.GapEst


