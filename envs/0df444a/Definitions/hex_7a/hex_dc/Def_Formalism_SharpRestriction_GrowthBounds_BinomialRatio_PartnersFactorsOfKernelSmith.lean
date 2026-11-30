-- Prove2me | Definitions.hex_7a.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PartnersFactorsOfKernelSmith
-- name    : Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PartnersFactorsOfKernelSmith
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:23:01.395763+00:00
-- url     : https://prove2.me/theorems/7adc10e2-e5fb-5e20-bba0-09a8709deccc
-- title:
--   Partners Factors Of Kernel Smith
-- statement:
--   Definitions and structural lemmas for Partners Factors Of Kernel Smith, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/PartnersFactorsOfKernelSmith.lean

import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_a5.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FactorsOfPerturb
import Definitions.hex_d0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptFin
import Definitions.hex_45.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TotalDegreeEplus
import Definitions.hex_e0.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExponentFactorialAddSingleOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
section Gen
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
def SmithData {r s t : ℕ} (form : SegVs O r s t → SegVs O r s t → KK O) (L : Submodule O (SegVs O r s t)) (n : ℕ)
    (al be : Fin n → SegVs O r s t) (β : Fin n → SegBlock s r) : Prop :=
  (∀ i, al i ∈ L ∧ be i ∈ L) ∧ (∀ i b, b ≠ β i → al i b = 0 ∧ be i b = 0) ∧
    (∀ i l, i ≠ l → form (al i) (be l) = 0) ∧ LinearIndependent O al ∧
    Submodule.span O (Set.range al) = L ∧ Submodule.span O (Set.range be) = L
end Gen
def SmithAt (C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc : ℝ) : Prop :=
  ∀ (X : Loc) [NeZero X.m] (W Qq O Kf : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
    [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) (jO : W →+* O) (w : O),
    UnramifiedQuadraticSetting X.p X.n' W Qq O Kf ι σ jO w → HIext C0 CYb Cde Ck CD Cb X → CBound Cc X →
    ∀ j : Fin (numSeg X.TT), ∃ (n : ℕ) (al be : Fin n → SegVs O X.m (segS X.TT j) (X.seg C0 CE1 CE2 j).t)
      (β : Fin n → SegBlock (segS X.TT j) X.m),
      SmithData (segForm O X.p X.m (X.seg C0 CE1 CE2 j)) (Lj O C0 CE1 CE2 Cm X j) n al be β
open Classical in

def CountSmithAt (C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc : ℝ) : Prop :=
  ∀ (X : Loc) [NeZero X.m] (W Qq O Kf : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
    [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) (jO : W →+* O) (w : O),
    UnramifiedQuadraticSetting X.p X.n' W Qq O Kf ι σ jO w → HIext C0 CYb Cde Ck CD Cb X → CBound Cc X →
    ∀ (j : Fin (numSeg X.TT)) (Dj : ℝ) (L₁ : Submodule O (SegVs O X.m (segS X.TT j) (X.seg C0 CE1 CE2 j).t)), 0 ≤ Dj →
      GoodSub X.p (segForm O X.p X.m (X.seg C0 CE1 CE2 j)) (Lj O C0 CE1 CE2 Cm X j) L₁ Dj →
      ∀ (n : ℕ) (al be : Fin n → SegVs O X.m (segS X.TT j) (X.seg C0 CE1 CE2 j).t)
        (β : Fin n → SegBlock (segS X.TT j) X.m),
        SmithData (segForm O X.p X.m (X.seg C0 CE1 CE2 j)) (Lj O C0 CE1 CE2 Cm X j) n al be β →
        Module.finrank O L₁ ≤
          (Finset.univ.filter fun i => vLE X.p (segForm O X.p X.m (X.seg C0 CE1 CE2 j) (al i) (be i)) Dj).card
def RestSmith : Prop := TransportedAlt fun C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc => SmithAt C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc
def RestCountSmith : Prop :=
  TransportedAlt fun C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc => CountSmithAt C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc
section Rank
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
end Rank
open Classical in

def KerSmithAt (C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc : ℝ) : Prop :=
  ∀ (X : Loc) [NeZero X.m] (W Qq O Kf : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
    [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) (jO : W →+* O) (w : O),
    UnramifiedQuadraticSetting X.p X.n' W Qq O Kf ι σ jO w → HIext C0 CYb Cde Ck CD Cb X → CBound Cc X →
    ∀ (j : Fin (numSeg X.TT)) (Dj : ℝ) (L₁ : Submodule O (SegVs O X.m (segS X.TT j) (X.seg C0 CE1 CE2 j).t)), 0 ≤ Dj →
      GoodSub X.p (segForm O X.p X.m (X.seg C0 CE1 CE2 j)) (Lj O C0 CE1 CE2 Cm X j) L₁ Dj →
      ∀ (n : ℕ) (al be : Fin n → SegVs O X.m (segS X.TT j) (X.seg C0 CE1 CE2 j).t)
        (β : Fin n → SegBlock (segS X.TT j) X.m),
        SmithData (segForm O X.p X.m (X.seg C0 CE1 CE2 j)) (Lj O C0 CE1 CE2 Cm X j) n al be β →
        ∀ a : Fin n → O, (∑ i, a i • al i) ∈ L₁ →
          (∀ i, vLE X.p (segForm O X.p X.m (X.seg C0 CE1 CE2 j) (al i) (be i)) Dj → a i = 0) → a = 0
def RestKerSmith : Prop :=
  TransportedAlt fun C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc => KerSmithAt C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc
section Ker
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
end Ker
def BilinAt (C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc : ℝ) : Prop :=
  ∀ (X : Loc) [NeZero X.m] (W Qq O Kf : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
    [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) (jO : W →+* O) (w : O),
    UnramifiedQuadraticSetting X.p X.n' W Qq O Kf ι σ jO w → HIext C0 CYb Cde Ck CD Cb X → CBound Cc X →
    ∀ (j : Fin (numSeg X.TT)) (n : ℕ) (al be : Fin n → SegVs O X.m (segS X.TT j) (X.seg C0 CE1 CE2 j).t)
        (β : Fin n → SegBlock (segS X.TT j) X.m),
        SmithData (segForm O X.p X.m (X.seg C0 CE1 CE2 j)) (Lj O C0 CE1 CE2 Cm X j) n al be β →
        ∀ a η : Fin n → O, segForm O X.p X.m (X.seg C0 CE1 CE2 j) (∑ i, a i • al i) (∑ i, η i • be i) =
          ∑ i, algebraMap O (KK O) (a i * η i) * segForm O X.p X.m (X.seg C0 CE1 CE2 j) (al i) (be i)
section Bilin
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
end Bilin
end Formalism.MainNotions.ColumnSystems.Pf


