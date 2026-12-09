-- Prove2me | solution 1 for BlochQuantumDL.thm5_signed_distance_eigenvector_certificates
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:04:03.1503+00:00
-- url     : https://prove2.me/submissions/4864dc57-e2c7-41a3-a917-0a864a5588cb

import Definitions.hex_08.hex_31.Def_BlochQuantumDistanceLaplacianCore_8BTSYM

open BlochQuantumDL BlochQuantumDL.ZS6 BlochQuantumDL.ZQ6 BlochQuantumDL.ZG
theorem solution :
    checkSignedDistanceEigenvectors = true := by
  decide
