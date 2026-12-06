-- Prove2me | Definitions.hex_6b.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSlice
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSlice
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:33:38.870487+00:00
-- url     : https://prove2.me/theorems/6bc36d03-86d4-5634-b114-ab30e0823435
-- title:
--   PSlice
-- statement:
--   Definitions and structural lemmas for PSlice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PSlice.lean

import Definitions.hex_13.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSplit
import Definitions.hex_81.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_MultHasCompactSupport
import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_92.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableG
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_65.hex_48.Thm_GlobalTheory_AutMult_IsIsotypicAlg_refl
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_3d.hex_41.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_refl
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf finH)
open PositivityTheory.RgBcC.Bridge (along atW)
open scoped Classical InnerProductSpace
attribute [local instance] PositivityTheory.Rg.BcB.E.borelH
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PositivityTheory.Rg.BcB.CG
namespace Slice
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
abbrev RA (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) (v : InfinitePlace E) : Type :=
  ({w : InfinitePlace E // w ≠ v} → G a) × ((InfinitePlace E → G b) × Hf E a b)
def restA [MeasurableSpace (G a)] [MeasurableSpace (G b)] [MeasurableSpace (Hf E a b)] (μa : Measure (G a))
    (μb : Measure (G b)) (ν : Measure (Hf E a b)) (v : InfinitePlace E) : Measure (RA E a b v) :=
  (Measure.pi fun _ : {w : InfinitePlace E // w ≠ v} => μa).prod ((Measure.pi fun _ : InfinitePlace E => μb).prod ν)
def ιA (v : InfinitePlace E) (t : G a) : H E a b := splitH a b (Pi.mulSingle v t, (1, 1))
def σA (v : InfinitePlace E) (r : RA E a b v) : H E a b :=
  splitH a b (fun w => if h : w = v then 1 else r.1 ⟨w, h⟩, r.2)
variable {Ma : Mods E a} {Mb : Mods E b} {κ : Type} [Fintype κ]
abbrev eb (M : Mods E a) (v : InfinitePlace E) (q : Ix (M v)) : (M v).V := stdOrthonormalBasis ℂ (M v).V q
def cA (v : InfinitePlace E) (ka : Kers Ma) (kb : Kers Mb) (ψ : Matrix κ κ (Hf E a b → ℂ)) (i j : Io Ma Mb κ)
    (r : RA E a b v) : ℂ :=
  (∏ w : {w : InfinitePlace E // w ≠ v}, ent (Ma w) (ka w (r.1 w).val) (i.1.1 w) (j.1.1 w)) *
    (∏ w, ent (Mb w) (kb w (r.2.1 w).val) (i.1.2 w) (j.1.2 w)) * ψ i.2 j.2 r.2.2
section Meas
variable [MeasurableSpace (G a)] [MeasurableSpace (G b)] [MeasurableSpace (Hf E a b)]
def Rv (v : InfinitePlace E) (μa : Measure (G a)) (μb : Measure (G b)) (ν : Measure (Hf E a b)) (ka : Kers Ma)
    (kb : Kers Mb) (ψ : Matrix κ κ (Hf E a b → ℂ)) (f : Io Ma Mb κ → H E a b → ℂ) (i : Io Ma Mb κ) (p : H E a b) :
    (Ma v).V :=
  ∑ q : Ix (Ma v), (∑ j ∈ Finset.univ.filter (fun j : Io Ma Mb κ => j.1.1 v = q),
    ∫ r, cA v ka kb ψ i j r * f j (p * σA v r) ∂restA μa μb ν v) • eb Ma v q
def FA (v : InfinitePlace E) (μa : Measure (G a)) (μb : Measure (G b)) (ν : Measure (Hf E a b)) (ka : Kers Ma)
    (kb : Kers Mb) (ψ : Matrix κ κ (Hf E a b → ℂ)) (f : Io Ma Mb κ → H E a b → ℂ) (i : Io Ma Mb κ) (y : GA E a)
    (m₂ : GA E b) : Mat a → (Ma v).V := fun x =>
  if hx : x ∈ GLs a then Rv v μa μb ν ka kb ψ f i ((y, m₂) * ιA v (GeneralLinearGroup.mkOfDetNeZero x hx)) else 0
end Meas
section Main
variable [MeasurableSpace (G a)] [BorelSpace (G a)] [MeasurableSpace (G b)] [BorelSpace (G b)]
  [MeasurableSpace (Hf E a b)] [BorelSpace (Hf E a b)] {μa : Measure (G a)} [μa.IsHaarMeasure]
  {μb : Measure (G b)} [μb.IsHaarMeasure] {ν : Measure (Hf E a b)} [ν.IsHaarMeasure]
instance uniqueEqV (v : InfinitePlace E) : Unique {w : InfinitePlace E // w = v} :=
  ⟨⟨⟨v, rfl⟩⟩, fun w => Subtype.ext w.2⟩
def eqA (v : InfinitePlace E) :
    ((InfinitePlace E → G a) × ((InfinitePlace E → G b) × Hf E a b)) ≃ᵐ G a × RA E a b v :=
  ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : InfinitePlace E => G a) (fun w => w = v)).prodCongr
    (MeasurableEquiv.refl _)).trans
    (MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.funUnique {w : InfinitePlace E // w = v} (G a)).prodCongr
      (MeasurableEquiv.refl _)))
end Main
end Slice
end PositivityTheory.Rg.BcB.CG
end


