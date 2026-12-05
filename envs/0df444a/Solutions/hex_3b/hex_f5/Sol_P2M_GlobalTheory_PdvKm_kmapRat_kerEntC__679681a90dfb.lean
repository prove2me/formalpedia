-- Prove2me | solution 1 for P2M_GlobalTheory_PdvKm_kmapRat_kerEntC__679681a90dfb
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:41:01.81258+00:00
-- url     : https://prove2.me/submissions/976bac2e-b64a-435d-afb3-1e1eb91bb9bd

import Mathlib
import Definitions.hex_d9.hex_02.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_JetsRationalOfKernelRationality
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_3c.hex_87.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_KerEntHyp
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_0f.hex_07.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_KernelRationalReferenceTuple
import Theorems.hex_e4.hex_6b.Thm_GlobalTheory_PdvKm_frameWeightPolyDivByDet_proof
import Theorems.hex_25.hex_43.Thm_GlobalTheory_PdvKm_kmapRat_kerEntC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.PdvKm
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.MainNotions Formalism.L2.Ker
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : G.Inst D L} {Gl : G.LatInst D} {K : G.Consts} {Y : DivX D} {cX : ExtraC}
  {ex : Extra D L hT Gi Gl K Y cX}
theorem solution (t : KerEntTied ex) (P : Examples₂.EntPl D) (B : PlaceMatrixFamily D) (hK : KerEntHyp P t.O B Y ex.tw)
    (he : t.ent = kerEntC P t.O B hK) (hRK : t.RK) : OrbitPlaces.KmapRat t.ent := by
  exact kmapRat_kerEntC frameWeightPolyDivByDet_proof t P B hK he hRK
