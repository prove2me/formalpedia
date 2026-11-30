-- Prove2me | Definitions.hex_a9.hex_fb.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntFrExtM
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_IntFrExtM
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T14:35:00.827669+00:00
-- url     : https://prove2.me/theorems/a9fb6c43-b816-5a2b-87f8-ee8546399d18
-- title:
--   Int Fr Ext M
-- statement:
--   Definitions and structural lemmas for Int Fr Ext M, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/IntFrExtM.lean

import Definitions.hex_b6.hex_3e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CoreProofs
import Definitions.hex_62.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartDirectionsIntegral
import Definitions.hex_66.hex_2b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ModelDef
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_ea.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_PartitionExtendByZeroAntitone
import Definitions.hex_75.hex_47.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsOfValILeOne
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
section ValCrit
end ValCrit
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
section Open
def PlaceOf {l : Level H} (c : Coeff l) : Prop :=
  ∀ (T : CDVR) (io : c.F →+* T.Fr), T.FinRes →
    ∃ (p : ℕ) (W : ValuationSubring ℂ) (_ : p.Prime) (_ : (p : ℂ) ∈ W.nonunits) (b : c.V W →+* T.V),
      (algebraMap T.V T.Fr).comp b = io.comp (c.V W).subtype
variable {D : Datum H} {l : Level H}
def FrOfAbPt (Xo : Moduli D l) (c : Coeff l) : Prop :=
  ∀ {O : Type} [CommRing O] (β : O →+* c.F) (Y : Model Xo c β), PushInvertible Y.t.G Y.t.PP.L →
    ∀ (T : CDVR) (io : c.F →+* T.Fr) (x : Sp T.Fr ⟶ Xo.X) (yF : Sp T.Fr ⟶ Xo.XF c) (yT : Sp T.V ⟶ Y.X),
      yF ≫ pullback.fst _ _ = x → yF ≫ pullback.snd _ _ = spMap io →
      spMap (algebraMap T.V T.Fr) ≫ yT = yF ≫ Y.j → Set.range yT ⊆ abLocus Y.t.G →
      letI := io.toAlgebra; ∃ y : FrPt Xo c T.Fr, y.x = x ∧ Nonempty (IntData Xo c T io y)
end Open
section Proofs
variable {D : Datum H} {l : Level H}
end Proofs
section Place
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
end Place
section Level
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
end Level
section Definite
open Formalism.BasicNotions Formalism.MainNotions
end Definite
end Formalism.L2.Pj


