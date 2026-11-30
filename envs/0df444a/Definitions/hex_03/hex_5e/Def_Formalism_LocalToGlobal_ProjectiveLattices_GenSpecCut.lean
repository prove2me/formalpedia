-- Prove2me | Definitions.hex_03.hex_5e.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenSpecCut
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_GenSpecCut
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T21:40:22.405122+00:00
-- url     : https://prove2.me/theorems/035e62b9-dcde-5624-9df0-86533978fc99
-- title:
--   Gen Spec Cut
-- statement:
--   Definitions and structural lemmas for Gen Spec Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/GenSpecCut.lean

import Definitions.hex_ad.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenValInjPf
import Definitions.hex_ad.hex_cd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GenBridgeC
import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  (Xo : Moduli Dw l) (c : Coeff l)
def SepXSt : Prop := IsSeparated Xo.s
def LocDomSt : Prop := ∀ P : Xo.XF c, IsDomain ((Xo.XF c).presheaf.stalk P)
def stkAlg (P : Xo.XF c) : Algebra c.F ((Xo.XF c).presheaf.stalk P) :=
  (Spec.preimage ((Xo.XF c).fromSpecStalk P ≫ strK)).hom.toAlgebra
def xStk (P : Xo.XF c) : Sp ((Xo.XF c).presheaf.stalk P) ⟶ Xo.X :=
  (Xo.XF c).fromSpecStalk P ≫ pullback.fst Xo.s (spMap (IntermediateField.inclusion c.le).toRingHom)
def LocFrSt : Prop :=
  ∀ P : Xo.XF c, letI := stkAlg Xo c P; ∃ y : FrPt Xo c ((Xo.XF c).presheaf.stalk P), y.x = xStk Xo c P
variable {Xo c}
variable (Xo c) in

def FrGenChartSt (hG : GenFrEx Xo c) : Prop :=
  ∀ (p : TRing c.F) (y : FrPt Xo c p.R) (m : Ideal p.R) [m.IsMaximal],
    ∃ (Z : Comp Xo c) (q : TRing c.F) (yq : FrPt Xo c q.R),
      (∃ (p' : TRing c.F) (lam : p.R →ₐ[c.F] p'.R) (a : q.R →ₐ[c.F] p'.R)
          (μ : p'.R →ₐ[c.F] Localization.AtPrime m) (y' : FrPt Xo c p'.R),
        FrMap lam y y' ∧ FrMap a yq y' ∧ μ.comp lam = locM c.F m) ∧
      ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra c.F Ω) (κ : Om Z →ₐ[c.F] Ω) (γ : q.R →ₐ[c.F] Ω)
        (w w₀ : FrPt Xo c Ω) (t : Ix Dw → Ωˣ),
        Function.Injective γ ∧ FrMap γ yq w ∧ FrMap κ (genFr hG Z) w₀ ∧ FrBor t w₀ w
end Formalism.L2.Pj


