-- Prove2me | solution 1 for Formalism.L2.Col.hi_count_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:03:03.104258+00:00
-- url     : https://prove2.me/submissions/c0b79fb6-eb02-4187-a80f-32d8cc06ce2a

import Definitions.hex_63.hex_18.Def_Formalism_LocalToGlobal_Columns_HeckeInertSq
import Definitions.hex_98.hex_f3.Def_Formalism_LocalToGlobal_Columns_PathCountSymmetricHolds
import Definitions.hex_95.hex_1c.Def_Formalism_LocalToGlobal_Columns_HeckeInertComm
import Theorems.hex_d0.hex_d1.Thm_Formalism_L2_Col_hi_middle_unique
import Theorems.hex_b8.hex_0e.Thm_Formalism_L2_Col_hi_exchange
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module Pointwise
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
open Classical
namespace Formalism.L2.Col
theorem _root_.solution {I J : Ideal (𝓞 E)} (hIJ : I ⊔ J = ⊤) (hIc : HiConj I) (hJc : HiConj J) (hI0 : I ≠ ⊥)
    (hJ0 : J ≠ ⊥) {Rx Ry : Submodule (𝓞 E) (Sp E n) → Submodule (𝓞 E) (Sp E n) → Prop} (hx : HiBd I Rx)
    (hy : HiBd J Ry) (px : HiPar Rx) (py : HiPar Ry)
    (sTx : ∀ N N', Rx N N' → ∀ R : ST, SameAt R.1 N N') (sGx : ∀ N N', Rx N N' → ∀ w : SG, SameAt w.1 N N')
    (sTy : ∀ N N', Ry N N' → ∀ R : ST, SameAt R.1 N N') (sGy : ∀ N N', Ry N N' → ∀ w : SG, SameAt w.1 N N')
    (A B : DecoSet E n ST SG → Finset (DecoSet E n ST SG))
    (hA : ∀ d e, e ∈ A d ↔ Rx d.1.N e.1.N ∧ e.1.f = d.1.f ∧ e.1.be = d.1.be)
    (hB : ∀ d e, e ∈ B d ↔ Ry d.1.N e.1.N ∧ e.1.f = d.1.f ∧ e.1.be = d.1.be) (d f : DecoSet E n ST SG) :
    ((A d).filter fun e => f ∈ B e).card = ((B d).filter fun e => f ∈ A e).card := by
  have hJI : J ⊔ I = ⊤ := by rw [sup_comm]; exact hIJ
  have hL : ((A d).filter fun e => f ∈ B e).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro e₁ he₁ e₂ he₂
    rw [Finset.mem_filter, hA, hB] at he₁ he₂
    exact hi_middle_unique hIJ hx hy he₁.1.1 he₁.2.1 he₂.1.1 he₂.2.1 he₁.1.2.1 he₁.1.2.2 he₂.1.2.1 he₂.1.2.2
  have hR : ((B d).filter fun e => f ∈ A e).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro e₁ he₁ e₂ he₂
    rw [Finset.mem_filter, hB, hA] at he₁ he₂
    exact hi_middle_unique hJI hy hx he₁.1.1 he₁.2.1 he₂.1.1 he₂.2.1 he₁.1.2.1 he₁.1.2.2 he₂.1.2.1 he₂.1.2.2
  have hiff : 0 < ((A d).filter fun e => f ∈ B e).card ↔ 0 < ((B d).filter fun e => f ∈ A e).card := by
    rw [Finset.card_pos, Finset.card_pos]
    constructor
    · rintro ⟨e, he⟩
      rw [Finset.mem_filter, hA, hB] at he
      obtain ⟨⟨h1, hf1, hb1⟩, h2, hf2, hb2⟩ := he
      obtain ⟨e', g1, g2, gf, gb⟩ := hi_exchange hIJ hJc hI0 hJ0 hx hy px py sTy sGy h1 h2
      refine ⟨e', ?_⟩
      rw [Finset.mem_filter, hB, hA]
      exact ⟨⟨g1, gf, gb⟩, g2, hf2.trans (hf1.trans gf.symm), hb2.trans (hb1.trans gb.symm)⟩
    · rintro ⟨e, he⟩
      rw [Finset.mem_filter, hB, hA] at he
      obtain ⟨⟨h1, hf1, hb1⟩, h2, hf2, hb2⟩ := he
      obtain ⟨e', g1, g2, gf, gb⟩ := hi_exchange hJI hIc hJ0 hI0 hy hx py px sTx sGx h1 h2
      refine ⟨e', ?_⟩
      rw [Finset.mem_filter, hA, hB]
      exact ⟨⟨g1, gf, gb⟩, g2, hf2.trans (hf1.trans gf.symm), hb2.trans (hb1.trans gb.symm)⟩
  rcases Nat.eq_zero_or_pos ((A d).filter fun e => f ∈ B e).card with h0 | hp
  · have hn : ¬ 0 < ((B d).filter fun e => f ∈ A e).card := fun hp => by
      have := hiff.2 hp
      omega
    omega
  · have := hiff.1 hp
    omega
end Formalism.L2.Col
