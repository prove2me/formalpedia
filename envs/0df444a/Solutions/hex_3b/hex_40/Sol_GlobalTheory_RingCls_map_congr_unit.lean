-- Prove2me | solution 1 for GlobalTheory.RingCls.map_congr_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:21:49.433131+00:00
-- url     : https://prove2.me/submissions/dc2fa1b5-4395-4981-b9be-dde698efb57b

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_da.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdInfMulFinPart
import Definitions.hex_c9.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRingClassHost
import Theorems.hex_9c.hex_7d.Thm_GlobalTheory_RingCls_tame
import Theorems.hex_07.hex_54.Thm_GlobalTheory_RingCls_map_finPartI
import Theorems.hex_48.hex_75.Thm_GlobalTheory_Mem_Chr_Determ_continuous_localIdele
import Theorems.hex_94.hex_f6.Thm_GlobalTheory_Mem_Chr_finPartI_mem_unitIdl
import Theorems.hex_43.hex_a5.Thm_GlobalTheory_Mem_LocTriv_tendsto_part


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions GlobalTheory.HeckeGal Filter Topology
open GlobalTheory GlobalTheory.RingCls
variable {E : Type} [Field E] [NumberField E]
variable {B : Type} [CommGroup B]
namespace GlobalTheory.RingCls
theorem _root_.solution [IsTotallyComplex E] [Finite B] {l : ℕ} (hl : l.Prime) (hB : ∀ x : B, ∃ n : ℕ, x ^ (l ^ n) = 1)
    (Q : Finset (HeightOneSpectrum (𝓞 E))) (ψ : Ideles E →* B) (hψ : IsOpen (ψ.ker : Set (Ideles E)))
    (hu : ∀ v, v ∉ Q ∨ v ∈ placesOver E l → ∀ x, IsUnitAt v x → ψ (localIdele E v x) = 1)
    {a : Ideles E} (ha : a ∈ unitIdl E) (hQ : ∀ v ∈ Q, Valued.v ((a : AdeleRing (𝓞 E) E).2 v - 1) < 1) :
    ψ a = 1 := by
  rw [← map_finPartI]
  refine (ψ.ker.isClosed_of_isOpen hψ).mem_of_tendsto
    (GlobalTheory.Mem.LocTriv.tendsto_part (finPartI_mem_unitIdl.2 ha) fun _ => rfl) (Eventually.of_forall fun S => ?_)
  refine Subgroup.prod_mem _ fun v _ => ?_
  by_cases h : v ∉ Q ∨ v ∈ placesOver E l
  · exact hu v h _ (ha v)
  · rw [not_or, not_not] at h
    exact tame hl hB h.2 (ψ.comp (localIdele E v)) (hψ.preimage (Determ.continuous_localIdele v)) _ (hQ v h.1)
end GlobalTheory.RingCls
