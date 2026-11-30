-- Prove2me | solution 1 for Formalism.L2.Pj.derivAt_of_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:50:16.691851+00:00
-- url     : https://prove2.me/submissions/9c9a1e8d-b804-47c4-8d95-680a9e2e2328

import Definitions.hex_df.hex_37.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnifLeaves
import Definitions.hex_41.hex_25.Def_Formalism_LocalToGlobal_ProjectiveLattices_FibreUniformisationLevelTwo
import Theorems.hex_bb.hex_2b.Thm_Formalism_L2_Pj_derivAt_exists
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
variable {g : ℕ} {e : Fin g ≃ Σ τ : E →+* ℂ, Fin (Dw.mult τ)}
  {F : FamilyUnif Xo (σ.comp (IntermediateField.inclusion c.le).toRingHom) (fun j => relab c σ (e j).1)}
namespace Formalism.L2.Pj
theorem _root_.solution (hL : ExpLin e F) {i : Fin F.n} {P : (F.Di i).La →+ (Fin g → ℂ)}
    (hP : IsPeriod (F.Di i) (fun j => relab c σ (e j).1) P) {m : ℕ} {w : Fin m → (Fin g → ℂ)}
    {vs : Fin m → (Sp (DualNumber (CAt σ)) ⟶ Xo.univ.t.G.left)} {cf : Fin m → ℂ}
    {v : Sp (DualNumber (CAt σ)) ⟶ Xo.univ.t.G.left}
    (hvs : ∀ j, IsDerivAt0 (fun z => (F.ex i P z).left) (w j) (vs j)) (hc : IsCombAt (F.u i P) vs cf v) :
    IsDerivAt0 (fun z => (F.ex i P z).left) (∑ j, cf j • w j) v := by
  obtain ⟨v', hv'⟩ := derivAt_exists hP (∑ j, cf j • w j)
  have hc' := hL i P hP m w vs cf v' hvs hv'
  have hvv : v = v' := by
    unfold IsCombAt at hc hc'
    obtain ⟨u, hu1, hu2⟩ := hc
    obtain ⟨u', hu1', hu2'⟩ := hc'
    have huu : u = u' := funext fun j => by
      first
        | exact Over.OverMorphism.ext ((hu1 j).trans (hu1' j).symm)
        | (ext; exact (hu1 j).trans (hu1' j).symm)
    rw [← hu2, ← hu2', huu]
  rw [hvv]
  exact hv'
end Formalism.L2.Pj
