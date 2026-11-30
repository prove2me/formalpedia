-- Prove2me | solution 1 for Formalism.MainNotions.EmbeddingTypes.rowAt_conj_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T17:15:42.802585+00:00
-- url     : https://prove2.me/submissions/c4ccc32a-6405-4f5c-8aee-f12ac179acc6

import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_b5.hex_0a.Def_Formalism_WachLatticeTwists_TheoremNFiveSplit
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted
import Theorems.hex_ba.hex_72.Thm_Formalism_MainNotions_EmbeddingTypes_rank_second_lattice_le
import Theorems.hex_3a.hex_e9.Thm_Formalism_MainNotions_EmbeddingTypes_rowAt_le
import Theorems.hex_eb.hex_67.Thm_Formalism_MainNotions_EmbeddingTypes_locDeg_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Module Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.EmbeddingTypes
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} (L : LocTheory)
  (nbr : Br.NBr N) (i : N.Loc) (ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i))) (π : N.X i)
  (w : HeightOneSpectrum (𝓞 H.E)) (hw : w ∈ placesOver H.E (N.l i))
namespace Formalism.MainNotions.EmbeddingTypes
theorem _root_.solution (r : N.X i → (GE N →* GL (Fin R.nV) (N.O i))) (e' m c0 : ℕ)
    {u : HeightOneSpectrum (𝓞 H.E)} (huw : IsConjPl H u w)
    (hBK : BlochKatoDim (Br.PD L nbr i w hw) (Br.LL nbr i w hw))
    (hS : Splits (Br.LL nbr i w hw) (K := Br.Kw nbr i w hw) (Qp := ℚ_[N.l i]))
    (hdeg : Br.DegW nbr i w hw)
    (hc : ∀ x, Continuous fun g => matRep (Br.loc nbr i w hw (T2O N i ρ π)) g x)
    (hcr : IsCrys (Br.PD L nbr i w hw) (matRep (Br.loc nbr i w hw (T2O N i ρ π))))
    (h0 : H0V (matRep (Br.loc nbr i w hw (T2O N i ρ π))) = ⊥)
    (hF : FilCount (Br.PD L nbr i w hw) (matRep (Br.loc nbr i w hw (T2O N i ρ π))))
    (hdual : ∀ (τ : Br.Kw nbr i w hw →ₐ[ℚ_[N.l i]] Br.LL nbr i w hw) (a : ℤ),
      multV (Br.PD L nbr i w hw) (matRep (Br.loc nbr i w hw (T2O N i ρ π))) τ a =
        multV (Br.PD L nbr i w hw) (matRep (Br.loc nbr i w hw (WpO N i ρ π))) τ (-a - 1))
    (hJ : ∀ τ : Br.Kw nbr i w hw →ₐ[ℚ_[N.l i]] Br.LL nbr i w hw, ∃ C Lo : Finset ℤ,
      (∀ a ∈ C, a < 0) ∧ Lo.card ≤ m ∧
      ∀ a, multV (Br.PD L nbr i w hw) (matRep (Br.loc nbr i w hw (WpO N i ρ π))) τ a =
        if a ∈ C ∪ Lo then 1 else 0)
    (hLift : LiftAt (Br.PD L nbr i w hw) (O := Br.OLL nbr i w hw)
      (fun x : N.X i => ⇑(Br.loc nbr i w hw (rDuO N i r x))) e')
    (lenH0 : ℕ∞)
    (hH1f : lenModPow (Br.PD L nbr i w hw) (Br.locLat nbr i w hw (T2O N i ρ π)) e' ≤
      (e' : ℕ∞) * (finrank (Br.LL nbr i w hw)
        (FiniteCohomology (Br.PD L nbr i w hw) (matRep (Br.loc nbr i w hw (T2O N i ρ π)))) : ℕ∞) *
        lenOl (Br.PD L nbr i w hw) (O := Br.OLL nbr i w hw) + lenH0)
    (hH0 : lenH0 ≤ (R.r : ℕ∞) * (c0 : ℕ∞) * lenOl (Br.PD L nbr i w hw) (O := Br.OLL nbr i w hw))
    (hfin : lenOl (Br.PD L nbr i w hw) (O := Br.OLL nbr i w hw) ≠ ⊤) :
    RowAt (Br.PD L nbr i w hw) (O := Br.OLL nbr i w hw)
      (fun x : N.X i => ⇑(Br.loc nbr i w hw (rDuO N i r x))) ⇑(Br.loc nbr i w hw (T2O N i ρ π))
      ((locDeg H.E u : ℚ) * (m : ℚ) * (e' : ℚ) + (R.r : ℚ) * (c0 : ℚ)) := by
  have hrk := rank_second_lattice_le L nbr i ρ π w hw hBK hS hdeg hc hcr h0 hF m hdual hJ
  rw [locDeg_conj w huw] at hrk
  exact rowAt_le L nbr i ρ π w hw r e' (locDeg H.E u) m c0 hLift hrk lenH0 hH1f hH0 hfin
end Formalism.MainNotions.EmbeddingTypes
