-- Prove2me | solution 1 for GroundTheory.Global.exists_forall_valued_le_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:48:13.528469+00:00
-- url     : https://prove2.me/submissions/be297870-f994-4d78-85d4-fc887cfba15f

import Mathlib
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_6b.hex_41.Def_GroundTheory_GlobalFields_TateThesis_TracePairing
import Definitions.hex_6a.hex_3c.Def_GroundTheory_GlobalFields_TateThesis_ArchChars
import Definitions.hex_68.hex_e8.Def_GroundTheory_GlobalFields_TateThesis_NoSmallSubgroups
import Definitions.hex_82.hex_b3.Def_GroundTheory_GlobalFields_Adele_IdeleBasis
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum NumberField.mixedEmbedding Topology Filter WithZero
open scoped NumberField.AdeleRing _root_.RestrictedProduct FourierTransform
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution {v : HeightOneSpectrum (𝓞 K)} {W : Set (v.adicCompletion K)}
    (hW : W ∈ 𝓝 (0 : v.adicCompletion K)) :
    ∃ n : ℕ, ∀ y : v.adicCompletion K, Valued.v y ≤ exp (-(n : ℤ)) → y ∈ W := by
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds.1 hW
  set c := MonoidWithZeroHom.ValueGroup₀.embedding γ.1 with hc
  have hc0 : c ≠ 0 := fun h ↦ γ.ne_zero
    (MonoidWithZeroHom.ValueGroup₀.embedding_injective (h.trans (map_zero _).symm))
  refine ⟨(-(log c)).toNat + 1, fun y hy ↦ hγ ?_⟩
  change Valued.v.restrict (y - 0) < γ.1
  rw [sub_zero, Valuation.restrict_lt_iff_lt_embedding, ← hc]
  refine hy.trans_lt (lt_of_lt_of_eq ?_ (exp_log hc0))
  rw [exp_lt_exp]
  omega
end GroundTheory.Global
