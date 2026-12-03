-- Prove2me | solution 1 for Formalism.L2.Col.finite_between
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T07:01:13.068646+00:00
-- url     : https://prove2.me/submissions/263d647c-bead-42f9-a7c5-1ee58cd90870

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Pointwise
namespace Formalism.L2.Col
theorem _root_.solution {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] (A B : Submodule R W)
    (hfin : Finite (B ⧸ A.comap B.subtype)) : {M : Submodule R W | A ≤ M ∧ M ≤ B}.Finite := by
  have : Finite (Submodule R (B ⧸ A.comap B.subtype)) :=
    Finite.of_injective (fun q => (q : Set (B ⧸ A.comap B.subtype))) SetLike.coe_injective
  have key : ∀ M, A ≤ M → M ≤ B →
      (((M.comap B.subtype).map (A.comap B.subtype).mkQ).comap (A.comap B.subtype).mkQ).map B.subtype = M := by
    intro M h1 h2
    rw [Submodule.comap_map_mkQ, sup_eq_right.2 (Submodule.comap_mono h1), Submodule.map_comap_subtype,
      inf_eq_right.2 h2]
  refine Set.Finite.of_injOn (f := fun M => (M.comap B.subtype).map (A.comap B.subtype).mkQ)
    (t := Set.univ) (fun _ _ => Set.mem_univ _) ?_ Set.finite_univ
  intro M hM M' hM' h
  rw [← key M hM.1 hM.2, ← key M' hM'.1 hM'.2]
  exact congrArg (fun q => (q.comap (A.comap B.subtype).mkQ).map B.subtype) h
end Formalism.L2.Col
