-- Prove2me | solution 1 for UpperTheory.V.KH.permCard
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:45:06.206495+00:00
-- url     : https://prove2.me/submissions/a4451dd9-94d3-452c-8268-798653e1071e

import Definitions.hex_dd.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_FaceDSingle
import Definitions.hex_08.hex_b1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_OrbStep
import Definitions.hex_88.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_PermSplit
import Definitions.hex_1e.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_GroupHomologyLongExact
import Definitions.hex_20.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_CardStep
import Definitions.hex_f3.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_PermTrans
import Definitions.hex_74.hex_1d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_PermEmpty
import Definitions.hex_c4.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_Transport
import Definitions.hex_fa.hex_ea.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_PermCard
import Theorems.hex_8c.hex_7c.Thm_UpperTheory_V_KH_cardStep
import Theorems.hex_75.hex_bc.Thm_UpperTheory_V_KH_les
import Theorems.hex_c9.hex_ef.Thm_UpperTheory_V_KH_orbStep
import Theorems.hex_b7.hex_48.Thm_UpperTheory_V_KH_permEmpty
import Theorems.hex_cd.hex_05.Thm_UpperTheory_V_KH_permSplit
import Theorems.hex_85.hex_2b.Thm_UpperTheory_V_KH_permTrans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory UpperTheory.V.KH
namespace UpperTheory.V.KH
theorem _root_.solution :
    ∀ (G : Type) [Group G] (s j A : ℕ) (X : Type) [MulAction G X], OrbLe G X A → StabLe G X s →
      1 ≤ s → CardLe (groupHomology (permRep G X) (j + 1)) (s ^ (A * s ^ (j + 1))) := by
  intro G _ s j A
  have hempty : ∀ (A : ℕ) (X : Type) [MulAction G X] [IsEmpty X], 1 ≤ s →
      CardLe (groupHomology (permRep G X) (j + 1)) (s ^ (A * s ^ (j + 1))) := by
    intro A X _ _ hs
    obtain ⟨h1, h2⟩ := permEmpty G X (j + 1)
    exact ⟨h1, h2.trans (Nat.one_le_pow _ _ hs)⟩
  induction A with
  | zero =>
    intro X _ hO _ hs
    haveI : IsEmpty X := ⟨fun x => by
      obtain ⟨hf, hc⟩ := hO
      haveI : Nonempty (MulAction.orbitRel.Quotient G X) := ⟨Quotient.mk'' x⟩
      have := Nat.card_pos (α := MulAction.orbitRel.Quotient G X)
      omega⟩
    exact hempty 0 X hs
  | succ A ih =>
    intro X _ hO hS hs
    rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
    · exact hempty _ X hs
    · obtain ⟨U, V, hUV, hne, htr, hSU, hSV, hOV⟩ := orbStep G X A s x hO hS
      obtain ⟨f, g, hf, hfg, hg⟩ := permSplit G X U V hUV
      obtain ⟨⟨u, v, huv⟩, -⟩ := les G _ _ _ f g hf hfg hg (j + 1)
      have h1 := permTrans G U s j hSU
      have h2 := ih V hOV hSV hs
      have h3 := cardStep _ _ _ u v _ _ huv h1 h2
      have e : s ^ (s ^ (j + 1)) * s ^ (A * s ^ (j + 1)) = s ^ ((A + 1) * s ^ (j + 1)) := by
        rw [← pow_add]; congr 1; ring
      rwa [e] at h3
end UpperTheory.V.KH
