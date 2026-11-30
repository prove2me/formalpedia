-- Prove2me | solution 1 for Formalism.L2.Pj.srel_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:27:01.376154+00:00
-- url     : https://prove2.me/submissions/8809a532-d533-4fe2-97bd-9e660684666e

import Definitions.hex_07.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenSpecSep
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_62.hex_e8.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenSpecDesc
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace Formalism.L2.Pj
theorem _root_.solution {S : Type} [CommRing S] {x x' : Sp S ⟶ Xo.X} (hx : x' = x) (s : LB.Sec (PPx x))
    (s' : LB.Sec (PPx x')) (pm : Gx x' ⟶ Gx x)
    (h1 : pm ≫ (snd (Over.mk x) Xo.univ.t.G).left = (snd (Over.mk x') Xo.univ.t.G).left)
    (h2 : pm ≫ (fst (Over.mk x) Xo.univ.t.G).left = (fst (Over.mk x') Xo.univ.t.G).left) (a : S) :
    (∀ (i : Fin 1 → Xo.univ.t.PP.L.ι) (h : (PPx x').U i ≤ pm ⁻¹ᵁ (PPx x).U i),
        (pm.appLE _ _ h).hom (scal x a i * s.f i) = s'.f i) ↔
      ∀ i, (hx ▸ s').f i = scal x a i * s.f i := by
  subst hx
  have e1 : pm ≫ pullback.fst (Over.mk x').hom Xo.univ.t.G.hom =
      𝟙 _ ≫ pullback.fst (Over.mk x').hom Xo.univ.t.G.hom := by
    rw [Category.id_comp]
    exact h2
  have e2 : pm ≫ pullback.snd (Over.mk x').hom Xo.univ.t.G.hom =
      𝟙 _ ≫ pullback.snd (Over.mk x').hom Xo.univ.t.G.hom := by
    rw [Category.id_comp]
    exact h1
  have hpm : pm = 𝟙 (Gx x') := pullback.hom_ext e1 e2
  subst hpm
  have e : ∀ (U : (Gx x').Opens) (h : U ≤ (𝟙 (Gx x')) ⁻¹ᵁ U), Scheme.Hom.appLE (𝟙 (Gx x')) U U h = 𝟙 _ := by
    intro U h
    rw [Scheme.Hom.appLE, Scheme.Hom.id_app]
    refine (Category.id_comp _).trans ?_
    rw [← (Gx x').presheaf.map_id]
    rfl
  constructor
  · intro H i
    have := H i (fun _ hp => hp)
    erw [e] at this
    exact this.symm
  · intro H i h
    erw [e]
    exact (H i).symm
end Formalism.L2.Pj
