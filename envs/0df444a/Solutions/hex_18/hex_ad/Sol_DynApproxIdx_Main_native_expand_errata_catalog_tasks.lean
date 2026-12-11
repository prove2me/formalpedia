-- Prove2me | solution 1 for DynApproxIdx.Main.native_expand_errata_catalog_tasks
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:35:25.115201+00:00
-- url     : https://prove2.me/submissions/62878f87-71cb-48ef-a34d-939f69fdc402

import Definitions.hex_29.hex_28.Def_DynApproxIdx_Main_NativeErrataCatalogTasks

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataCatalogTasks

theorem solution : NativeErrataCatalogTasks.Spec := by
  intro edit task
  cases task with
  | root budget reach rows =>
    cases budget with
    | zero => cases edit <;> simp [advance,contents,prepareFor,StaticCatalogs.prepare,SubstitutionCoordinates.prepareH]
    | succ k =>
      constructor
      · cases edit <;> simp [advance,contents,prepareFor,layerFor,StaticCatalogs.prepare,SubstitutionCoordinates.prepareH]
      · intro x member
        obtain rfl : x=Task.layer k (reach+(if edit then 1 else 0)) reach rows := List.mem_singleton.mp member
        apply Prod.Lex.left
        omega
  | layer k lowerReach reach rows =>
    cases reach with
    | zero => cases edit <;> simp [advance,contents,layerFor,StaticCatalogs.prepareLayer,SubstitutionCoordinates.prepareLayerH]
    | succ m =>
      constructor
      · cases edit <;> simp [advance,contents,prepareFor,layerFor,familyFor,StaticCatalogs.prepareLayer,
          SubstitutionCoordinates.prepareLayerH,List.flatMap_append,List.flatMap_map,List.append_assoc]
      · intro x member
        change x∈(familyFor edit rows).lower.map (.root k lowerReach)++(familyFor edit rows).child.map (.layer k lowerReach m) at member
        rcases List.mem_append.mp member with left | right
        · obtain ⟨db,_,rfl⟩:=List.mem_map.mp left
          exact Prod.Lex.left _ _ (by omega)
        · obtain ⟨db,_,rfl⟩:=List.mem_map.mp right
          exact Prod.Lex.right _ (Nat.lt_succ_self m)
