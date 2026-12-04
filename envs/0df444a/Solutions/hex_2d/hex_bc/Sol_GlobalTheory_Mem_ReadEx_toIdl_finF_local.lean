-- Prove2me | solution 1 for GlobalTheory.Mem.ReadEx.toIdl_finF_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:28:15.628249+00:00
-- url     : https://prove2.me/submissions/447d4a50-80ae-445d-9b7a-f446c4475184

import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_da.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdInfMulFinPart
import Definitions.hex_af.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqOfMapEq
import Definitions.hex_83.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfCongSet
import Theorems.hex_b1.hex_15.Thm_GlobalTheory_Mem_ReadEx_afIso_one_tmul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_8d.hex_d8.Thm_GlobalTheory_Mem_LocTriv_ev_local_ne
import Theorems.hex_f1.hex_d2.Thm_GlobalTheory_Mem_LocTriv_ev_local_self
import Theorems.hex_46.hex_32.Thm_GlobalTheory_Mem_LocTriv_ev_part_mem
import Theorems.hex_e3.hex_c6.Thm_GlobalTheory_Mem_LocTriv_ev_part_not_mem
import Theorems.hex_5c.hex_81.Thm_GlobalTheory_Mem_LocTriv_part_fst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2
open Formalism.L2.DIV (AfE RInt congN congU intU suppAt inertAt wildAt ratId idF GoodPl)
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ReadEx
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.Mem.ReadEx
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (k : Fˣ) :
    toIdl F E (finF F E (localIdele F v (atFin v k))) = locF F v k := by
  have hm : ∀ Q, Q ∈ aboveF (L := E) F v ↔ Q.under (𝓞 F) = v := fun Q => (finite_aboveF F v).mem_toFinset
  have h1 : toIdl F E (finF F E (localIdele F v (atFin v k))) =
      LocTriv.part (toIdl F E (finF F E (localIdele F v (atFin v k)))) (aboveF F v) := by
    refine Units.ext (Prod.ext (LocTriv.part_fst _ _).symm (FiniteAdeleRing.ext _ fun P => ?_))
    by_cases hP : P ∈ aboveF (L := E) F v
    · exact (LocTriv.ev_part_mem _ hP).symm
    · refine Eq.trans ?_ (LocTriv.ev_part_not_mem _ hP).symm
      have h2 := afIso_one_tmul (P := P) (k := (1 : F)) (a := (localIdele F v (atFin v k) : AdeleRing (𝓞 F) F).2)
        ((LocTriv.ev_local_ne (fun e => hP ((hm P).2 e)) (atFin v k)).trans (map_one (algebraMap F _)).symm)
      rw [map_one, map_one] at h2
      exact h2
  rw [h1]
  refine Finset.prod_congr rfl fun P hP => congrArg _ (Units.ext ?_)
  obtain rfl := (hm P).1 hP
  exact afIso_one_tmul (P := P) (k := (k : F)) (LocTriv.ev_local_self _ (atFin _ k))
end GlobalTheory.Mem.ReadEx
