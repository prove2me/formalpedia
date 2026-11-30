-- Prove2me | Definitions.hex_ad.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenValInjPf
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_GenValInjPf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T21:32:49.448973+00:00
-- url     : https://prove2.me/theorems/ad4c12b2-97c2-58d8-b416-ad868fd037f8
-- title:
--   Gen Val Inj Pf
-- statement:
--   Definitions and structural lemmas for Gen Val Inj Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/GenValInjPf.lean

import Definitions.hex_cb.hex_7a.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveOpen
import Definitions.hex_bf.hex_e0.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartWD
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_d5.hex_f2.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAddIntNonneg
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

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
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
section Gen
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable (Xo c) in

def GenSpecSt (hG : GenFrEx Xo c) : Prop :=
  ∀ (p : TRing c.F) (y : FrPt Xo c p.R) (m : Ideal p.R) [m.IsMaximal],
    ∃ (Z : Comp Xo c) (q : TRing c.F) (yq : FrPt Xo c q.R),
      (∃ (p' : TRing c.F) (lam : p.R →ₐ[c.F] p'.R) (a : q.R →ₐ[c.F] p'.R)
          (μ : p'.R →ₐ[c.F] Localization.AtPrime m) (y' : FrPt Xo c p'.R),
        FrMap lam y y' ∧ FrMap a yq y' ∧ μ.comp lam = locM c.F m) ∧
      ∀ (p₀ : TRing c.F) (φ₀ : p₀.R →ₐ[c.F] Om Z) (y₀ : FrPt Xo c p₀.R), FrMap φ₀ y₀ (genFr hG Z) →
        ∃ (B : TRing c.F) (β : q.R →ₐ[c.F] B.R) (β₀ : p₀.R →ₐ[c.F] B.R) (yB y₀B : FrPt Xo c B.R)
          (tB : Ix Dw → (B.R)ˣ) (Ω : Type) (_ : Field Ω) (_ : Algebra c.F Ω)
          (κ : Om Z →ₐ[c.F] Ω) (γ : B.R →ₐ[c.F] Ω),
          FrMap β yq yB ∧ FrMap β₀ y₀ y₀B ∧ FrBor tB y₀B yB ∧ γ.comp β₀ = κ.comp φ₀ ∧
            Function.Injective (γ.comp β)
end Gen
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {T : Top D}
end Formalism.L2.Pj


