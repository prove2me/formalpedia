-- Prove2me | Definitions.hex_f3.hex_99.Def_WeilConjectures_Etale_SepLimit_IsLimitEtaleCone
-- name    : WeilConjectures_Etale_SepLimit_IsLimitEtaleCone
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:20:04.093158+00:00
-- url     : https://prove2.me/theorems/f399c2da-fdb4-5035-9278-05d66e922537
-- title:
--   $\operatorname{Spec}(C\otimes_FK_s)$ is the limit of the $\operatorname{Spec}(C\otimes_FL)$
-- statement:
--   For a separable algebraic extension $K_s/F$ and an $F$-algebra $C$, `isLimitEtaleCone` is the limit structure on `etaleCone F Ks C`: $\operatorname{Spec}(C\otimes_FK_s)$ is the limit of the étale $\operatorname{Spec}C$-schemes $\operatorname{Spec}(C\otimes_FL)$, $L$ running over the finite subextensions of $K_s/F$. It comes from $C\otimes_FK_s=\operatorname{colim}_LC\otimes_FL$ and the fact that $\operatorname{Spec}$ turns colimits of rings into limits of schemes.
-- source:
--   Stacks Project, chapter Limits of Schemes (chapter PDF compiled 2026-07-14), Lemma 2.1 (tag 01YW), p. 2. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cb.hex_59.Def_WeilConjectures_Etale_SepLimit_IsLimitEtaleConeDefsHeavy

/-! # Definition of `WeilConjectures.Etale.SepLimit.isLimitEtaleCone` (published as a definition, D328) -/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct IntermediateField

namespace WeilConjectures.Etale.SepLimit

variable (F Ks : Type) [Field F] [Field Ks] [Algebra F Ks]

variable (C : Type) [CommRing C] [Algebra F C]

def isLimitEtaleCone [Algebra.IsSeparable F Ks] : IsLimit (etaleCone F Ks C) := by
  haveI : Algebra.IsAlgebraic F Ks := inferInstance
  let h := isLimitOfPreserves Scheme.Spec (isColimitRingCocone F Ks C).op
  exact IsLimit.ofIsoLimit (IsLimit.equivOfNatIsoOfIso (Iso.refl _) _ _ (Iso.refl _) h)
    (Iso.refl _)

end WeilConjectures.Etale.SepLimit
end

end


