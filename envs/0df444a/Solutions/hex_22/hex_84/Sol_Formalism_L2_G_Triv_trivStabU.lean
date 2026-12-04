-- Prove2me | solution 1 for Formalism.L2.G.Triv.trivStabU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:17:55.728087+00:00
-- url     : https://prove2.me/submissions/eaf4fa93-458c-4547-a58b-8994eb0bb610

import Definitions.hex_3c.hex_4d.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsStab
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_ed.hex_ce.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_GenCoprime
import Definitions.hex_0c.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_FiniteClassSetOfFiniteIndex
import Definitions.hex_ea.hex_09.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_GramDetIsUnit
import Definitions.hex_6e.hex_e9.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_GramTotallyDefinite
import Theorems.hex_ce.hex_ac.Thm_Formalism_L2_G_Triv_gram_totally_definite
import Theorems.hex_0d.hex_d9.Thm_Formalism_L2_G_Triv_U_stab
import Theorems.hex_a9.hex_4d.Thm_Formalism_BasicNotions_Spaces_baseGram_isHermitian
import Theorems.hex_f0.hex_5e.Thm_Formalism_L2_G_Triv_exists_place
import Theorems.hex_4f.hex_68.Thm_Formalism_L2_G_Triv_gen_triv
import Theorems.hex_a0.hex_6c.Thm_Formalism_L2_G_isUnit_det_gram0
import Theorems.hex_31.hex_63.Thm_Formalism_L2_G_sig_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.G
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Triv
open Formalism.L2.G.Cmp
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {gp : Fin 2 → ℕ}
    {ι' : Type} [Fintype ι'] {hc : ι' → HCParam R} {C : ColumnChain R ι' hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V}
namespace Formalism.L2.G.Triv
theorem _root_.solution (L : ColLevel R F E sp gp C A clsLat) (hp : ∀ i, (gp i).Prime) (hne : gp 0 ≠ gp 1) : TrivStabU L := by
  intro x γ hγ
  choose v hv using fun i => exists_place (F := F) (gp i) (hp i)
  apply Subtype.ext
  exact gen_triv sp.cm.sig sp.gram0 (sig_conj sp.cm) sp.baseGram_isHermitian (isUnit_det_gram0 sp) (gram_totally_definite sp)
    L.Lb L.Lb_fin L.Lb_span L.U (fun z hz w => U_stab L z hz w) gp hp hne v hv
    (fun i => (RingHom.fst _ _).comp (L.splitG i (v i) (hv i)).toRingHom)
    (fun i => L.frG i (v i) (hv i))
    (fun i z hz => (L.Uloc_g i (v i) (hv i) _ (L.Uloc_le (v i) (((L.U_eq z).1 hz).2 (v i)))).1
      (((L.U_eq z).1 hz).2 (v i)))
    x γ γ.2 (Subgroup.mem_subgroupOf.1 hγ)
end Formalism.L2.G.Triv
