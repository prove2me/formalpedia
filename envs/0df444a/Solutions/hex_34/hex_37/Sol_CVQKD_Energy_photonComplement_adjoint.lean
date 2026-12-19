-- Prove2me | solution 1 for CVQKD.Energy.photonComplement_adjoint
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:28.541276+00:00
-- url     : https://prove2.me/submissions/81a4b2e3-c31d-42ef-a812-8249dd7ab613

import Definitions.hex_ea.hex_cf.Def_CVQKD_Energy_Definitions
import Definitions.hex_09.hex_72.Def_CVQKD_Energy_Definitions_GaussExt
import Definitions.hex_68.hex_3a.Def_CVQKD_Energy_OpticalMoments
import Definitions.hex_bf.hex_d8.Def_CVQKD_Energy_RadialBall
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b6.hex_e1.Def_CVQKD_Fock_Summability
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff

noncomputable section

section
/-! Full ambient occupation-space assembly of the actual heterodyne ball.
Every matrix element is identified; the high-energy order bound is proved
on arbitrary completed vectors by the summable occupation inner product. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical
open MeasureTheory
namespace CVQKD.Energy
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.Operator CVQKD.TraceClass ContinuousLinearMap
variable {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]

omit [Nonempty M] [Fintype M] [DecidableEq M] in
private theorem photonCutoff_adjoint (K : ℕ) : (photonCutoff M K).adjoint = photonCutoff M K :=
  (show (photonCutoff M K).IsSymmetric from
    occupationProjection_selfAdjoint (fun d : Occupation M => d.degree ≤ K)).clm_adjoint_eq
end CVQKD.Energy
end

/-! Full ambient occupation-space assembly of the actual heterodyne ball.
Every matrix element is identified; the high-energy order bound is proved
on arbitrary completed vectors by the summable occupation inner product. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical
open MeasureTheory
open CVQKD
open CVQKD.Energy
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.Operator CVQKD.TraceClass ContinuousLinearMap
variable {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
omit [Nonempty M] [Fintype M] [DecidableEq M]

theorem solution (K : ℕ) :
    (1 - photonCutoff M K).adjoint = 1 - photonCutoff M K := by
  rw [map_sub, adjoint_one, photonCutoff_adjoint]
