-- Prove2me | solution 3 for BookProof.Qg3DGaugeEsa.coreRepPoly_equiv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:47:21.468186+00:00
-- url     : https://prove2.me/submissions/cd5c556a-5443-4bbd-a905-8ffb3f180fe3

-- Generated from ChapterQg3DGaugeEsa.lean — theorem BookProof.Qg3DGaugeEsa.coreRepPoly_equiv
import Mathlib
import Definitions.hex_81.hex_f7.Def_ChapterQg3DGaugeEsa
open BookProof.Qg3DGaugeEsa



open Finset MvPolynomial
open BookProof.HermiteProductCore BookProof.YangMillsHermite
open BookProof.FarisLavine
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.HermiteRelative
open BookProof.FullQuadratic
open BookProof.QuantumGravity3DGauge
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

noncomputable section
theorem solution (p : MvPolynomial (Fin 84) ℂ) :
    (coreRepPoly 84).equiv p = coreEquiv p := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold coreRepPoly; try unfold equiv; try unfold coreEquiv; first | rfl | omega | ring | norm_num | simp_all | grind)
