-- Prove2me | solution 1 for GlobalTheory.T.flag_torus_component_point_relation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:23:21.553639+00:00
-- url     : https://prove2.me/submissions/5c7f0e12-a76d-4136-aa3e-efbd002a9b5e

import Mathlib
import Definitions.hex_57.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusComponentPointRelation
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_65.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusComponentPointRelationStatement
import Theorems.hex_d2.hex_26.Thm_GlobalTheory_ShFam_GalCarry_exists_unique_ptRel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β) (T : Tw Z) (F : Type) [Field F] (e : F ≃+* c.F) (σ : c.F →+* ℂ) (N : ℕ) (U : Formalism.L2.PjFree.Unf Xo c σ N) (Φ : FlagTor Z e U) (K : Type) [Field K] [IsAlgClosed K] (i : U.Comp) (p : Sp K ⟶ (Φ.C i).Y.X), ∃! q : Σ i' : U.Comp, (Sp K ⟶ (Φ.C i').Y.X), T.PtRel (Φ.C i) (Φ.C q.1) p q.2 := by
  first | exact @GlobalTheory.ShFam.GalCarry.exists_unique_ptRel | exact GlobalTheory.ShFam.GalCarry.exists_unique_ptRel | (intros; apply GlobalTheory.ShFam.GalCarry.exists_unique_ptRel <;> assumption)
end _root_.GlobalTheory.T
