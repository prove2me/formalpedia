-- Prove2me | Definitions.hex_dc.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselDatumAdelicVectorDecomposition
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselDatumAdelicVectorDecomposition
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T08:06:10.837484+00:00
-- url     : https://prove2.me/theorems/dc1c5855-5421-5cad-9b23-d120a809303d
-- title:
--   Bessel Datum Adelic Vector Decomposition
-- statement:
--   Definitions and structural lemmas for Bessel Datum Adelic Vector Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BesselDatumAdelicVectorDecomposition.lean

import Mathlib
import Definitions.hex_3a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselDatumAuxiliaryVectorOrthogonalImage
import Theorems.hex_9b.hex_26.Thm_GlobalTheory_BesselCompare_hA_add
import Theorems.hex_80.hex_70.Thm_GlobalTheory_BesselCompare_hA_smul
import Theorems.hex_ac.hex_9d.Thm_GlobalTheory_BesselCompare_hA_sum
import Theorems.hex_4b.hex_35.Thm_GlobalTheory_BesselCompare_hA_vec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.BesselData GlobalTheory.RootExch
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.BesselDecomp
open GlobalTheory.BesselCompare (hA_add hA_smul hA_sum hA_vec hD_swap_zero)
variable {D : D7} {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
def comb (d : BesselDatum A B ι) :
    (A.V × (Fin (d.ρ + 1) → D.host.E) × (Fin d.ρ → D.host.E)) →ₗ[D.host.E] B.V :=
  ι.coprod ((Fintype.linearCombination D.host.E d.aux).coprod (Fintype.linearCombination D.host.E d.f))
end GlobalTheory.BesselDecomp
end


