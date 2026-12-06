-- Prove2me | Definitions.hex_a9.hex_6e.Def_SscUnaryDivision
-- name    : SscUnaryDivision
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:05:42.669748+00:00
-- url     : https://prove2.me/theorems/a96e891c-5e94-5849-86de-19b05a1ac553
-- title:
--   Quotient, remainder and bounded exponentiation
-- statement:
--   Polynomial word routines implement exact division and remainder of unary word lengths and exponentiation up to an explicit cap.

import Definitions.hex_c2.hex_77.Def_SscUnaryArithmetic
import Definitions.hex_0b.hex_23.Def_SscWordLimit
import Definitions.hex_32.hex_6f.Def_SscPackingMachine

namespace Ssc.WordCode.UnaryDivision

open WordProcedure Resources UnaryArithmetic UnarySearch D1.PackingMachine

set_option maxRecDepth 4096

def checkCode : WordProcedure.Command 4 8 := WordProcedure.sequence [
  call ((binary BinaryWord.broadcast).place (Fin.castAddEmb 3)) 3 ![2,0],call atMost 3 ![3,1]]

def test : Operation 12 3 := operation checkCode (Fin.castAddEmb 1) 3
  (fun s=>[decide ((s 0).length*(s 2).length≤(s 1).length)]) (by
    intro s
    change checkCode.eval s 3=[decide ((s 0).length*(s 2).length≤(s 1).length)]
    simp (disch := decide) [checkCode,Operation.place,binary,BinaryWord.broadcast,atMost,operation,Function.update_of_ne,sizeCopies])

def divCode : WordProcedure.Command 5 18 := WordProcedure.sequence [
  call (lastIndex test) 2 ![0,1,0],clearAt 3,call (empty.place (Fin.castAddEmb 13)) 4 ![1],
  call (chooseWord.place (Fin.castAddEmb 14)) 2 ![4,2,3]]

theorem quotient (x y : List Bool) (p : 0<y.length) : scan (condition test x y) x.length 0 0=x.length/y.length := by
  have pred (i : ℕ) : condition test x y i=true ↔ i≤x.length/y.length := by
    simp [condition,test,operation,Nat.le_div_iff_mul_le p]
  simpa only [Nat.zero_min,Nat.zero_add,min_eq_right (Nat.div_le_self ..)] using threshold _ _ pred x.length 0

def divide : Operation 23 2 := operation divCode (Fin.castAddEmb 3) 2
  (fun s=>List.replicate ((s 0).length/(s 1).length) true) (by
    intro s
    change divCode.eval s 2=List.replicate ((s 0).length/(s 1).length) true
    by_cases eq : s 1=[]
    · simp (disch := decide) [divCode,Operation.place,chooseWord,empty,operation,eq]
    · have p := List.length_pos_iff.mpr eq
      simp (disch := decide) [divCode,Operation.place,chooseWord,empty,lastIndex,operation,eq,Function.update_of_ne,quotient (s 0) (s 1) p])

def modCode : WordProcedure.Command 4 23 := WordProcedure.sequence [
  call divide 2 ![0,1],call ((binary BinaryWord.broadcast).place (Fin.castAddEmb 18)) 2 ![2,1],
  call ((binary BinaryWord.drop).place (Fin.castAddEmb 18)) 2 ![0,2],bitAt 3 true,
  call ((binary BinaryWord.broadcast).place (Fin.castAddEmb 18)) 2 ![3,2]]

private theorem ones (n : ℕ) : BinaryWord.copies [true] n=List.replicate n true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [BinaryWord.copies_succ,ih,List.replicate_succ]

def modulo : Operation 27 2 := operation modCode (Fin.castAddEmb 2) 2 (fun s=>List.replicate ((s 0).length%(s 1).length) true) (by
  intro s
  change modCode.eval s 2=List.replicate ((s 0).length%(s 1).length) true
  simp (disch := decide) [modCode,Operation.place,divide,operation,binary,BinaryWord.broadcast,BinaryWord.drop,
    Function.update_of_ne,sizeCopies,ones]
  have h := Nat.mod_add_div (s 0).length (s 1).length
  omega)

def multiplyCapped : WordProcedure.Command 4 9 := WordProcedure.sequence [
  call ((binary BinaryWord.broadcast).place (Fin.castAddEmb 4)) 3 ![3,0],call WordLimit.takePrefix 3 ![3,2]]

theorem product (s : Store 4) : multiplyCapped.eval s=Function.update s 3 ((BinaryWord.copies (s 3) (s 0).length).take (s 2).length) := by
  funext j; fin_cases j <;> simp (disch := decide) [multiplyCapped,Operation.place,binary,BinaryWord.broadcast,WordLimit.takePrefix,operation,Function.update_of_ne]

def powLoop := counted 1 multiplyCapped (fun s=>by rw [product]; rfl) 0 (by
  intro B s big fit j
  rw [product,Nat.add_zero]
  by_cases eq : j=3
  · subst j; rw [Function.update_self,List.length_take]; exact (min_le_left ..).trans (fit 2)
  · rw [Function.update_of_ne eq]; exact fit j)

private theorem clamp (a b h : ℕ) : min h (b*min h a)=min h (b*a) := by
  rcases b with _|b
  · simp
  · by_cases le : a≤h
    · simp [min_eq_right le]
    · have a' : h≤a := by omega
      have large : h≤(b+1)*h := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right h (by omega : 1≤b+1)
      have larger := large.trans (Nat.mul_le_mul_left (b+1) a')
      rw [min_eq_left a',min_eq_left large,min_eq_left larger]

private theorem powerRun (fuel : List Bool) (s : Store 4) (small : (s 3).length≤(s 2).length) :
    (iterate 1 multiplyCapped.eval fuel s 3).length=min (s 2).length ((s 0).length^fuel.length*(s 3).length) := by
  induction fuel generalizing s with
  | nil => simp [iterate,min_eq_right small]
  | cons bit bs ih =>
    let a := Function.update s (1:Fin 4) bs
    let t := multiplyCapped.eval a
    have x : t 0=s 0 := by rw [show t=multiplyCapped.eval a from rfl,product]; rfl
    have h : t 2=s 2 := by rw [show t=multiplyCapped.eval a from rfl,product]; rfl
    have out : (t 3).length=min (s 2).length ((s 0).length*(s 3).length) := by
      change (multiplyCapped.eval a 3).length=_
      rw [product,Function.update_self,List.length_take,sizeCopies]; rfl
    change (iterate 1 multiplyCapped.eval bs t 3).length=_
    rw [ih t (by rw [h,out]; exact min_le_left ..),h,x,out,clamp,List.length_cons,pow_succ,Nat.mul_assoc]

def powerCode : WordProcedure.Command 4 9 := WordProcedure.sequence [
  bitAt 3 true,call WordLimit.takePrefix 3 ![3,2],powLoop]

theorem power (s : Store 4) :
    (powerCode.eval s 3).length=min (s 2).length ((s 0).length^(s 1).length) := by
  let a := Function.update s (3:Fin 4) ([true].take (s 2).length)
  have len : (a 3).length=min (s 2).length 1 := by simp [a]
  have setup : Function.update (Function.update s (3:Fin 4) [true]) 3 ([true].take (s 2).length)=a := by
    funext j; by_cases eq : j=3 <;> simp [a,eq,Function.update_of_ne]
  simp (disch := decide) only [powerCode,seq_cons,seq_nil,idle_eval,bitAt_eval,call_eval,WordLimit.takePrefix,operation,Function.comp_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Function.update_self,Function.update_of_ne,setup]
  change (iterate 1 multiplyCapped.eval (a 1) a 3).length=_
  rw [powerRun _ a (by rw [len]; exact min_le_left ..),len]
  change min (s 2).length ((s 0).length^(s 1).length*min (s 2).length 1)=_
  rw [clamp,Nat.mul_one]

end Ssc.WordCode.UnaryDivision


