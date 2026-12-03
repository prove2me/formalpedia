-- Prove2me | Definitions.hex_e8.hex_f0.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageOfSurj
-- name    : Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageOfSurj
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T08:13:53.777549+00:00
-- url     : https://prove2.me/theorems/e8f09c59-6967-5946-90ff-92b3ab29d19a
-- title:
--   Span Image Of Surj
-- statement:
--   Definitions and structural lemmas for Span Image Of Surj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/SpanImageOfSurj.lean

import Definitions.hex_43.hex_de.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_LatticeComparisonCompatible
import Definitions.hex_80.hex_4f.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.BasicNotions Formalism.L2.Forms NumberField
section Gen
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  (P : Places p O Kf) (α : Type) {LL : Type} [Field LL] (e : LL →+* Kf) (Mi : Submodule O (FnP P α))
end Gen
variable {D : D7} {X : Formalism.L2.Herm.Herm0 D}
structure CmpHypR (T : ∀ u : D.what₂.Word, Forms0 D u) (Gt : GatTies D) (I : CmpIn D X) : Prop where
  ex : ∀ u w hg, ValEx ((T u).cls0).lev (embT D) D.what₂.embLL (D.gat u w hg)
    (locAt X u w hg I.B) (Gt.gat_pos u w hg) (embFr T u) ((T u).cls0).y
  uniq : ∀ u w hg, ValUniq ((T u).cls0).lev (embT D) D.what₂.embLL (D.gat u w hg)
    (locAt X u w hg I.B) (Gt.gat_pos u w hg) (embFr T u) ((T u).cls0).y
  pos : ∀ u w hg v (s : Fin ((D.gat u w hg).P.n' v)) (x : D.host.E),
    I.embW u w hg (tEL D (Gt.gat_pos u w hg ⟨v, s⟩) (if Even s.val then x else sigD D x)) =
      (D.gat u w hg).P.ι v (((D.gat u w hg).P.σ v ^ s.val) ((locAt X u w hg I.B).iw v x))
  chi : ∀ u w hg i (γ : ((D.gat u w hg).lev i).Γ) (κ : ((T u).cls0).lev.U),
    (locAt X u w hg I.B).IsAway i γ κ.1 →
    ∃ r : D.what₂.LL, D.what₂.embLL r = (((T u).cls0).lev.chi κ : ℂ) ∧
      algebraMap (D.gat u w hg).O (D.gat u w hg).Kf (((D.gat u w hg).lev i).χ γ : (D.gat u w hg).O) * I.embW u w hg r = 1

  inj : ∀ u w hg, Function.Injective (cmpRec T Gt I u w hg)

  surj : ∀ u w hg, ∀ F ∈ (D.gat u w hg).M, RatFn (D.gat u w hg) (I.embW u w hg) F → ∃ x, cmpRec T Gt I u w hg x = F

  lat : ∀ u w hg x, cmpRec T Gt I u w hg x ∈ (D.gat u w hg).M ↔ x ∈ locW D.what₂.places w ((D.fm u).lat 0).L

  desc : ∀ u w hg, MRatSpan (D.gat u w hg).P (D.gat u w hg).comp (I.embW u w hg) (D.gat u w hg).M
end Formalism.L2.G.Cmp


