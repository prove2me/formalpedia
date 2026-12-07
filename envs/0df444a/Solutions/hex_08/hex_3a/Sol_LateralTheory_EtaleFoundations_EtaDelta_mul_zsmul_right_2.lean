-- Prove2me | solution 2 for LateralTheory.EtaleFoundations.EtaDelta.mul_zsmul_right
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:32:14.447977+00:00
-- url     : https://prove2.me/submissions/474c055c-adfd-40a1-a4ef-6da7b94dee00

import Definitions.hex_4d.hex_af.Def_Development_EtaleCohomology_TateTwists_CupflipHomotopyPf
import Definitions.hex_4d.hex_57.Def_Development_EtaleCohomology_TateTwists_EtaleAlexanderWhitneyCupLeibnizOfPairing
import Definitions.hex_b9.hex_f2.Def_Development_EtaleCohomology_TateTwists_CupflipEtaDeltaPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.KummerTheory.AW LateralTheory.EtaleFoundations.AWLeib
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.EtaDelta
variable {R : Type} [CommRing R]
theorem solution {I J K : Cx R} (μ : Pair I J K) (U : Scheme.{0}) (s t w : ℤ) (h : s + t = w) (c : ℤ)
    (a : Sec (I.X s) U) (b : Sec (J.X t) U) : μ.mul U s t w h a (c • b) = c • μ.mul U s t w h a b := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
