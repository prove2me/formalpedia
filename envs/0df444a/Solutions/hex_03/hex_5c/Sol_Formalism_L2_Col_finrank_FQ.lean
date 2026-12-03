-- Prove2me | solution 1 for Formalism.L2.Col.finrank_FQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:08:03.483893+00:00
-- url     : https://prove2.me/submissions/cc599715-390b-429d-8667-ceaeda121f5a

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_99.hex_af.Def_Formalism_LocalToGlobal_Divisibility_CoeffLemmas
import Definitions.hex_f5.hex_58.Def_Formalism_LocalToGlobal_UnitaryNorms_RealPl
import Definitions.hex_d8.hex_ad.Def_Formalism_LocalToGlobal_UnitaryNorms_ExistsCycAct
import Definitions.hex_c1.hex_75.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Inertia
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_9a.hex_75.Def_Formalism_LocalToGlobal_Columns_BaseHost
import Theorems.hex_78.hex_94.Thm_Formalism_FrobeniusOrbits_finrank_hostF
import Theorems.hex_de.hex_f7.Thm_Formalism_HC_HostAx_finrank_hostF
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bd.hex_d0.Thm_Formalism_L2_Host_Frame_mem_F
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Host.Frame.iso_coe



set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Host Formalism.L2.DIV Formalism.FrobeniusOrbits
variable {R : Ranks} {H : Formalism.BasicNotions.Host R} (T : Frame H)
include T
namespace Formalism.L2.Col
theorem _root_.solution : Module.finrank ℚ H.FQ = 2 * R.ord := by
  let f : H.F →+* H.FQ :=
    (T.j.toRingHom.comp H.F.subtype).codRestrict H.FQ (fun x => (T.mem_F x).1 x.2)
  have hsurj : Function.Surjective f := by
    intro y
    have hy : T.j (T.iso.symm ⟨y, H.FQ_le_EQ y.2⟩) = y := by
      rw [← T.iso_coe, AlgEquiv.apply_symm_apply]
    refine ⟨⟨T.iso.symm ⟨y, H.FQ_le_EQ y.2⟩, (T.mem_F _).2 (by rw [hy]; exact y.2)⟩, ?_⟩
    exact Subtype.ext hy
  let a : H.F ≃ₐ[ℚ] H.FQ := AlgEquiv.ofBijective (RingHom.toRatAlgHom f) ⟨f.injective, hsurj⟩
  rw [← a.toLinearEquiv.finrank_eq]
  exact H.finrank_hostF
end Formalism.L2.Col
