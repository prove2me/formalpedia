-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LBumpEx.U_isOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T00:45:32.787435+00:00
-- url     : https://prove2.me/submissions/399ba9b2-5f69-4863-950b-c518ac521c17

import Definitions.hex_22.hex_8f.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LBumpExA
import Definitions.hex_19.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_IntMatIsCompact
import Theorems.hex_16.hex_38.Thm_PositivityTheory_Rg_Rsw_L_LBumpEx_intMat_isOpen
import Theorems.hex_95.hex_0b.Thm_GlobalTheory_HostAdeleIso_intAE_mul_mem
import Theorems.hex_43.hex_65.Thm_GlobalTheory_IwaPlace_SdComap_natCast_mem_intAE
import Theorems.hex_96.hex_ae.Thm_PositivityTheory_Rg_Rsw_L_LBumpEx_cf_mem_of_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open IsDedekindDomain NumberField
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LBumpEx
variable {D : D7}
namespace PositivityTheory.Rg.Rsw.L.LBumpEx
theorem _root_.solution {S : Finset (Pl D)} {ef : AfE D} (hef : ef ∈ intAE D) (N m n : ℕ) :
    IsOpen (U S ef N m n : Set (Matrix (Fin m) (Fin n) (AfE D))) := by
  have : IsModuleTopology (Af D.host.F) (AfE D) := ⟨rfl⟩
  have : Module.Finite D.host.F D.host.E := Module.Finite.of_restrictScalars_finite ℚ _ _
  have : IsTopologicalRing (AfE D) := IsModuleTopology.isTopologicalRing (Af D.host.F) _
  refine AddSubgroup.isOpen_of_mem_nhds (U S ef N m n) (g := 0) ?_
  refine Filter.mem_of_superset ((intMat_isOpen m n).mem_nhds fun i j => zero_mem _) fun w hw => ?_
  exact ⟨fun v _ i j => cf_mem_of_mem (hw i j) v, fun i j =>
    GlobalTheory.HostAdeleIso.intAE_mul_mem D (GlobalTheory.IwaPlace.SdComap.natCast_mem_intAE N)
      (GlobalTheory.HostAdeleIso.intAE_mul_mem D hef (hw i j))⟩
end PositivityTheory.Rg.Rsw.L.LBumpEx
