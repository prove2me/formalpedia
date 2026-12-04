-- Prove2me | Definitions.hex_76.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DformRelEquivalence
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DformRelEquivalence
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T11:17:02.867236+00:00
-- url     : https://prove2.me/theorems/7679b66d-73a7-5c0a-ace0-eb1a4724c796
-- title:
--   Dform Rel Equivalence
-- statement:
--   Definitions and structural lemmas for Dform Rel Equivalence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DformRelEquivalence.lean

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_10.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_03.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOrbitFibreSwap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
namespace GlobalTheory.LKDef.Regroup
variable {p : ℕ} [Fact p.Prime] {G : HTGroup p}
def mkPair (B : DForm G) (y : GlobalTheory.LKCx.grp G B.β)
    (h : (minpoly G.F ((y.1.1 : G.Cˣ) : G.C)).natDegree = G.n ∧ (minpoly G.F ((y.1.1 : G.Cˣ) : G.C)).Separable) :
    DPair G where
  β := B.β
  γ := y.1.1
  c := y.1.2
  sym := B.sym
  sim := y.2.1
  reg := h
  trivAf := B.trivAf
  posR := B.posR
section Sum
variable (G)
abbrev Idx : Type := Σ q : DFCls G, ConjClasses (GlobalTheory.LKCx.grp G (Quot.out q).β)
def RegAt (x : Idx G) : Prop :=
  RegIrr G (((Quotient.out x.2 : GlobalTheory.LKCx.grp G (Quot.out x.1).β).1.1 : G.Cˣ) : G.C)
def toCls (x : {x : Idx G // RegAt G x}) : DCls G :=
  Quot.mk _ (mkPair (Quot.out x.1.1) (Quotient.out x.1.2) ⟨x.2.1, x.2.2.1⟩)
variable {G}
variable (wt : Polynomial G.F → ℂ) (Kf : Subgroup G.GAf) (f : G.GAf → ℂ) (K' : Subgroup (Gr G 1))
  (f' : Gr G 1 → ℂ)
def summand (d : DCls G) : ℂ :=
  if Irreducible (Quot.out d).pol then wt (Quot.out d).pol * (Quot.out d).term Kf f 1 K' f' else 0
end Sum
end GlobalTheory.LKDef.Regroup


