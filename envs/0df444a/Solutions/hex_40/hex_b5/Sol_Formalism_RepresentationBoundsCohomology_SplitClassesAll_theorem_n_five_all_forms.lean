-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.SplitClassesAll.theorem_n_five_all_forms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:17:17.621344+00:00
-- url     : https://prove2.me/submissions/6c666d4b-e9ba-40f1-b6bc-f7ce4076f29e

import Definitions.hex_e1.hex_7c.Def_Formalism_WachLatticeTwists_SplitClassesAll_Statement
import Definitions.hex_65.hex_85.Def_Formalism_WachLatticeTwists_SplitLocalLifts_SplitLocalLiftProofs_CompColk
import Definitions.hex_c9.hex_2a.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_TheoremNFiveTopSplitTb
import Definitions.hex_6d.hex_dd.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_PropLocContBK
import Definitions.hex_f9.hex_70.Def_Formalism_WachLatticeTwists_SplitClassesAll_SplitClassesProofs_TheoremNFiveAllForms
import Theorems.hex_15.hex_e6.Thm_Formalism_RepresentationBoundsCohomology_BR_c3
import Theorems.hex_8f.hex_22.Thm_Formalism_RepresentationBoundsCohomology_BR_theorem_n_five_top_variant
import Theorems.hex_7b.hex_ad.Thm_Formalism_RepresentationBoundsCohomology_JL_colFun
import Theorems.hex_6f.hex_2d.Thm_Formalism_RepresentationBoundsCohomology_JL_compColK__6f2d3b
import Theorems.hex_13.hex_6d.Thm_Formalism_RepresentationBoundsCohomology_JL_compColk
import Theorems.hex_08.hex_ec.Thm_Formalism_RepresentationBoundsCohomology_JT_rowBK
import Theorems.hex_d9.hex_83.Thm_Formalism_RepresentationBoundsCohomology_JT_rowsJ
import Theorems.hex_f2.hex_bd.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_h0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.SplitClassesAll
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Formalism.RepresentationBoundsCohomology.JL Formalism.RepresentationBoundsCohomology.JT Formalism.RepresentationBoundsCohomology.JS
set_option maxHeartbeats 4000000
namespace Formalism.RepresentationBoundsCohomology.SplitClassesAll
theorem _root_.solution : WachTwistTheoremAllTwists := by
  intro ℓ _ O _ _ _ _ X X' T T' Z p q b h1 h2 d _ _ R' _ hdet Tc _ _ _ _ G _ r χ E e₁ δ ι _ _ colIdx hinj
    D j e' hE2 he1 π' ρπ hρπ t ht bl hbl ρk hsurj hblk _ _ _ _ hcard1 sE tE δO what₂ qs deg s vhE H0
    Sha uT wT sT mT dT UT hEsum cols eO cB vδ N h0 c1
    L _ _ _ _ _ _ tens v₁ κ V _ _ _ _ _ _ iL qV Ff κz HcG Hc F Vo VS Io IS ε T₁ T₂ _ _ _ _ ρ₁ ρ₂ inc π
    γ lam Cs _ _ cls pr Fs Im I γQ ζ ζO nQ u rr gI s₀ u₁ y HW HV₂ _ _ _ _ _ _ _ _ qW jT pairW HfW Hf₂
    Pe _ _ _ _ _ _ ince eve heve PE _ _ _ _ _ _ incE evE hevE Hfe₁ HfE₁ HfE₂ uz
    hnu hs1 hs2 hε hδ hδO hrr hse hsE hincE hact huz hu hLe hLE hrat0 hb1 hb3 hb4 hFix hBK hC hOne hrest
  obtain ⟨a1, a2, a4, ⟨c1', c2, c3, c4, c5, c6, c7, c8⟩, a7, a8, a9, a10, a11, a12, a13⟩ := hFix
  choose Kc hKc using fun l => compColK ℓ O R' Tc G Pe L r χ (D (colIdx l)) ince v₁ eve heve hse
    (Hfe₁ l) (Ff l) (e' (colIdx l)) (j (colIdx l)) (κ l) (κz l) (c8 l).1 (c8 l).2.2.1 (hLe l)
  choose k0 hk0 using fun l => compColk ℓ O R' Tc G PE (blockRestrictedRepresentationType bl ρk c1) r χ E δO (D (colIdx l)) incE
    evE hincE hact hevE hsE (HfE₁ l) (HfE₂ l) (e' (colIdx l)) (u l) (uz l) (huz l) (hu l) (hLE l)
  obtain ⟨⟨g₀, n, hspan, hcard⟩, hcont⟩ := hrest Kc k0 hKc hk0
  have hrat : ∀ x', p x' ∉ Z →
      ∃ δx : FractionRing O, δx ≠ 0 ∧ (∀ v : EvalSp O d R' x', δ • v = δx • v) ∧
      Module.finrank (FractionRing O)
        (LinearMap.range (DistribSMul.toLinearMap (FractionRing O) (EvalSp O d R' x') E)) = 1 ∧
      Module.finrank (FractionRing O)
        (LinearMap.range (DistribSMul.toLinearMap (FractionRing O) (EvalSp O d R' x') e₁)) = 1 ∧
      (∀ η ∈ LinearMap.range (DistribSMul.toLinearMap (FractionRing O) (EvalSp O d R' x') E), η ≠ 0 →
        ∃ g : G, ((((χ g)⁻¹ : Tcˣ) : Tc) • r g) • η ≠ η) ∧
      (∀ l, ∃ L : Submodule (FractionRing O) (D (colIdx l) → EvalSp O d R' x'),
        LinearMap.range (colD (K := FractionRing O) (V := EvalSp O d R' x') r χ (D (colIdx l))) ≤ L ∧
        (∀ a, ∀ s ∈ LinearMap.range
            (DistribSMul.toLinearMap (FractionRing O) (EvalSp O d R' x') e₁),
          (fun g : D (colIdx l) => Kc l a g • s) ∈ L) ∧
        (∀ s ∈ LinearMap.range (DistribSMul.toLinearMap (FractionRing O) (EvalSp O d R' x') E),
          (fun g : D (colIdx l) => k0 l g • s) ∈ L) ∧
        Module.rank (FractionRing O)
            (L ⧸ (LinearMap.range
              (colD (K := FractionRing O) (V := EvalSp O d R' x') r χ (D (colIdx l)))).comap
              L.subtype) ≤
          (j (colIdx l) + Module.finrank (FractionRing O)
            (LinearMap.ker
              (colD (K := FractionRing O) (V := EvalSp O d R' x') r χ (D (colIdx l)))) : ℕ)) := by
    intro x' hx'
    obtain ⟨δx, q1, q2, q3, q4, q5, q6⟩ := hrat0 x' hx'
    refine ⟨δx, q1, q2, q3, q4, q5, fun l => ?_⟩
    obtain ⟨Lx, w1, w2, w3, w4⟩ := q6 l
    obtain ⟨⟨Kz, hKz1, hKz2⟩, -⟩ := hKc l
    obtain ⟨⟨kz, hkz1, hkz2⟩, -, -⟩ := hk0 l
    exact ⟨Lx, w1, fun a s _ => colFun O R' Tc G Pe (EvalSp O d R' x') r χ (D (colIdx l)) ince (Hfe₁ l)
        (Lx : Set _) w2 (Kc l a) (Kz a) (hKz1 a) (hKz2 a) s,
      fun s _ => colFun O R' Tc G PE (EvalSp O d R' x') r χ (D (colIdx l)) incE (HfE₁ l)
        (Lx : Set _) w3 (k0 l) kz hkz1 hkz2 s, w4⟩
  have hRows : ∀ w ∈ what₂, InRowRho (blockRestrictedRepresentationType bl ρk 0) r χ E (D w) ε ρ₁ inc π γ (Hc 0 w) (F 0 w) (cls w)
      (pr w) (Fs w) (Im w) := by
    intro w hw
    obtain ⟨C₁, CN2, CN, CA, CP, b1, b2, b3, b4, b5, b6, b7⟩ := a12 w hw
    obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := hBK w hw
    exact ⟨C₁, CN2, CN, CA, CP, b1, b2, b3, b4, b5, b6, b7,
      rowBK O _ (Hc 0 w) (HW w) (Cs w) (HV₂ w) (qW w) (jT w) (pr w) (pairW w) (HfW w)
        (Hf₂ w) (F 0 w) (Fs w) f2 f3 f4 f5 f6 f7⟩
  have hC' : ∀ c : Fin (t + 1), 2 ≤ (c : ℕ) →
      InChi (blockRestrictedRepresentationType bl ρk c) r χ E e₁ δ colIdx D j Kc k0 ℓ cB what₂ qs deg
        (fun w => cTB ℓ (sT w) (mT w) ((c : ℕ) - 1) (padicValNat ℓ (dT w)) (UT w))
        (Sha ((c : ℕ) - 1)) (HcG c) (Hc c) (F c) Io IS I γQ ζ ζO nQ := by
    intro c hc2
    obtain ⟨g1, g2, g4, g5, g6, z1, z2, z3, z4, z5⟩ := hC c hc2
    exact ⟨rowsJ ℓ O R' Tc G (blockRestrictedRepresentationType bl ρk c) r χ E D what₂ deg (Hc c) (F c) t ((c : ℕ) - 1) uT wT sT
      mT dT UT (by have := c.2; omega) g6, z1, hcont c, z2, z3, z4, z5⟩
  obtain ⟨k1, k2, k3, k6, k7, k8, k9, z1, z2, z3, z4, z5⟩ := hOne
  exact theorem_n_five_top_variant O X X' T T' Z p q b h1 h2 d R' hdet Tc G r χ E e₁ δ ι colIdx hinj D j e' Kc k0 hE2 he1
    hrat g₀ n hspan π' ρπ hρπ t ht bl hbl ρk hsurj hblk hcard hcard1 sE tE δO ℓ cB what₂ qs deg s vhE H0
    Sha hEsum (fun l g => (hk0 l).2.1 g) L tens v₁ κ V iL qV Ff κz HcG Hc F Vo VS Io IS ε T₁ T₂ ρ₁ ρ₂
    inc π γ lam Cs cls pr Fs Im
    (fun c w => cTB ℓ (sT w) (mT w) ((c : ℕ) - 1) (padicValNat ℓ (dT w)) (UT w))
    I γQ ζ ζO nQ u rr gI s₀ u₁ y Fact.out hnu hs1 hs2 hε hδ hδO hrr hb1 hb3 hb4
    ⟨a1, a2, fun l a g hg => (hKc l).2 a g hg, a4, ⟨c1', c2, c3, c4, c5, c6, c7, c8⟩, hcont 0, a7, a8,
      a9, a10, a11, hRows, a13⟩
    (fun c hc2 => ⟨(hC c hc2).1, (hC c hc2).2.1, (hC c hc2).2.2.1, (hC c hc2).2.2.2.1, hC' c hc2⟩)
    ⟨k1, k2, k3, fun l g hg m => (hk0 l).2.2 g hg m, k6, k7, k8,
      rowsJ ℓ O R' Tc G (blockRestrictedRepresentationType bl ρk _) r χ E D what₂ deg (Hc _) (F _) t 0 uT wT sT mT dT UT
        (by omega) k9, z1, hcont _, z2, z3, z4, z5⟩
end Formalism.RepresentationBoundsCohomology.SplitClassesAll
