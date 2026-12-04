-- Prove2me | solution 1 for GlobalTheory.PdvKm.natW_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:14:03.523548+00:00
-- url     : https://prove2.me/submissions/45e83b9b-a6da-4bf8-9641-22a994c36018

import Mathlib
import Definitions.hex_d9.hex_02.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_JetsRationalOfKernelRationality
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_3c.hex_87.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_KerEntHyp
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_0f.hex_07.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_KernelRationalReferenceTuple
import Theorems.hex_d7.hex_30.Thm_GlobalTheory_PdvKm_clause1
import Theorems.hex_11.hex_1d.Thm_P2M_GlobalTheory_PdvKm_natW_succ__2a2c5755a695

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
variable {D : D7}
namespace GlobalTheory.PdvKm
theorem _root_.solution (hA : ∀ u i τ, i < D.R.m → Antitone (nuT D u i τ)) (u : D.what₂.Word) (i : ℕ) (hi : i < D.R.m)
    (τ : D.what₂.Tau) (r : Fin (D.R.N (i + 1))) :
    (lam hA u (i + 1) τ).natW r = extNu (D.R.N (i + 1)) (nuT D u i) τ r := by
  rw [natW_succ' hA u D.what₂.mu0 i hi τ r]
  have e : (fun τ r => (lam hA u i τ).natW r + nn D u i τ) = nuT D u i :=
    funext fun τ => funext fun r => clause1 hA u i hi τ r
  rw [e]
end GlobalTheory.PdvKm
