-- Prove2me | solution 2 for BookProof.Qg3DGaugeEsa.coreRepPoly_equiv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:35:35.264715+00:00
-- url     : https://prove2.me/submissions/4ce275c6-f820-4640-a12d-cd4f577d6d38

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
